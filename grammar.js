/// <reference types="tree-sitter-cli/dsl" />
// Precedences as declared in Init/Prelude.lean, Init/Notation.lean and Mathlib.
const PREC = {
  pipe: 1, alt: 18, iff: 20, arrow: 25, or: 30, bool_xor: 33, and: 35, not: 40, cmp: 50, range: 51, bind: 55, xor: 58, seq: 60, add: 65,
  cons: 67, sup: 68, inf: 69, mul: 70, smul: 73, neg: 75, pow: 80, comp: 90, prefix: 100, app: 110, max: 120,
  follow: -100, // see "Follow sets"
};
const sep1 = (rule, sep) => seq(rule, repeat(seq(sep, rule)));
const sep0 = (rule, sep) => optional(sep1(rule, sep));

// Sub-/superscripts that Mathlib appends to operators: →ₗ ≃ₜ =ᶠ ∘ₗ ⊗ₘ …
const S = '\\u00b2\\u00b3\\u00b9\\u2070-\\u209f\\u1d2c-\\u1d6a\\u1d78\\u1d9b-\\u1dbf\\u02b0-\\u02b8\\u02e0-\\u02e4\\u2c7c\\u2c7d';
const re = s => new RegExp(s);

// [associativity, precedence, operators needed as literals elsewhere, operator-only token]
const BINARY = [
  ['right', PREC.pipe, ['$'], ['<|']],
  ['left', PREC.pipe, [], ['|>']],
  ['right', PREC.alt, ['<|>'], []],
  ['right', PREC.iff, ['↔'], ['<->', '⇔']],
  ['right', PREC.arrow, [], [re(`⊢[${S}]+`), re(`⊣⊢[${S}]*`)]],
  ['right', PREC.arrow, ['→', '->'], [re(`→[${S}+*o⋆]+`), re(`[⟶↪↠⥤≌⟹⇀⟷⊸⟿↝][${S}+*o]*`), re(`≃[${S}+*o]+`)]],
  ['right', PREC.or, [], ['∨', '\\/', '<||>', re(`∨[${S}]+`), re(`[⊕⊻][${S}']*`)]],
  ['left', PREC.or, ['||'], []],
  ['left', PREC.bool_xor, [], ['^^']],
  ['right', PREC.and, ['×', "×'"], ['∧', '/\\', '<&&>', '⊼', re(`∧[${S}]+`), re(`×[${S}']*[${S}]`)]],
  ['left', PREC.and, ['&&'], []],
  ['left', PREC.range, [], ['...', '...<', '...=', '<...', '<...<', '<...=']],
  ['left', PREC.bind, [], ['>>=']],
  ['right', PREC.bind, [], ['=<<', '>=>', '<=<']],
  ['left', PREC.bind, [], ['|||']],
  ['left', PREC.xor, [], ['^^^']],
  ['left', PREC.seq, [], ['<<', '<*>', '*>', '<*', '&&&']],
  ['right', PREC.seq, [], ['>>', re(`⇨[${S}]*`)]],
  ['left', PREC.add, ['+', '-', '↾'], ['++', '∪', re(`[+][${S}]+`), re(`-[${S}]+`), re(`[∆⊞△⇂][${S}]*`)]],
  ['right', PREC.cons, ['::'], [re(`::[${S}]+`)]],
  ['left', PREC.sup, [], ['⊔']],
  ['left', PREC.inf, [], ['⊓']],
  ['left', PREC.mul, ['*', '%', '∂'], ['/', '\\', '∩', '↓∩', '＼', '／', re(`[*/%][${S}]+`), re(`[⊗∗⋆⬝⊛⊠⊙◫⨯⧸∙⨳⋊⋉≀⊚◁▷⊡∔⊟⊘⊖⋄⊎][${S}']*`)]],
  ['right', PREC.smul, [], [re(`•[${S}]*`)]],
  ['right', PREC.neg, [], [re(`▸[${S}]*`)]],
  ['left', PREC.neg, [], ['<<<', '>>>']],
  ['right', PREC.pow, [], [re(`\\^[${S}]*`)]],
  ['right', PREC.comp, [], [re(`''[${S}]*`), re(`⁻¹'[${S}]*`), re(`[∘≫⋙≪][${S}≫']*`)]],
  ['right', PREC.prefix, [], ['<$>', '<&>']],
];

// Only these can have an index, like in `M →ₗ[R] N`, since each needs its own states.
const INDEXED = [PREC.arrow, PREC.mul, PREC.comp];
const hasIndex = ([assoc, p, , toks]) => INDEXED.includes(p) && toks.length > 0;
// Not a rule of its own, since that would lose the precedence
const operand = ($, p = PREC.max) => choice($._op_term, $._lead_term, ...(p > PREC.arrow ? [seq($._no_arrow, $._never)] : []));
// The list shares its states with the others from the second element on.
const terms = $ => optional(seq($._term, optional(choice($._more_terms, ','))));
const oneOf = rules => rules.length === 1 ? rules[0] : choice(...rules);

// The scanner keeps track of brackets, so it reads them as well. All closing ones are the same token.
const BRACKETS = {
  '(': ['paren', ')'], '[': ['bracket', ']'], '{': ['brace', '}'], '{{': ['braces', '}}'], '⦃': ['strict', '⦄'],
  '⟨': ['angle', '⟩'], '‹': ['guillemet', '›'], '⟦': ['quotient', '⟧'], '⌊': ['floor', '⌋'], '⌈': ['ceil', '⌉'],
  '⁅': ['lie', '⁆'], '⟪': ['inner', '⟫'], '⌜': ['corner', '⌝'], '‖': ['norm', '‖'],
};
const close = ($, bracket) => $[`_r${BRACKETS[bracket][0]}`];
// Not a rule of its own, for when what comes next is lexed differently
const close_here = ($, bracket) => choice(alias($._close, BRACKETS[bracket][1]), seq($._unclosed, alias($._missing_close, BRACKETS[bracket][1])));
const enclosed = ($, bracket, ...rules) => seq(alias($[`_l${BRACKETS[bracket][0]}`], bracket), ...rules, close($, bracket));
// The bracket of a binder, or of something else that a term can't start with
const bound = ($, bracket, ...rules) => seq(alias($[`_binder_l${BRACKETS[bracket][0]}`], bracket), ...rules, close($, bracket));

// If a bracket isn't closed, the scanner returns `_unclosed`. Nothing matches after that, so that error
// recovery has to insert the closing bracket as a missing one.
const closing_brackets = Object.fromEntries(Object.values(BRACKETS).map(([name, bracket]) =>
  [`_r${name}`, $ => choice(alias($._close, bracket), seq($._unclosed, alias($._missing_close, bracket)))]));

/*
 * Follow sets
 *
 * Parse states can only be merged if the same tokens are valid in them. What may follow a term depends
 * on what is around it (`)`, `then`, the end of a block, …), so each context would get its own copy of
 * most of the parse table.
 *
 * To avoid that, all of these tokens are valid after every term, as far as the grammar is concerned.
 * This is done by the `*_follow` rules, which never match, since they end in a token that the scanner
 * never returns. The scanner keeps track of the open blocks and brackets, and only returns the layout
 * tokens and closing brackets that fit. After any other token that doesn't fit, the parser is stuck,
 * which the scanner notices as well, see `src/scanner.c`.
 *
 * If the number of states goes up a lot after a change, the reason is probably a term, an argument, or
 * a list of binders in a new context where fewer tokens are valid.
 */

const follow = ($, rule, ...tokens) => prec(PREC.follow, seq(rule, choice(...tokens), $._nothing));

// The name doesn't matter, but without one, all of these tokens would be listed in `node-types.json` as
// children of every node that contains a term.
const dead_end = ($, rule) => alias(rule, $.hole);

// Tokens that are valid in the same places. Every token is a column in the parse table, so one is better than
// several if the tree doesn't have to tell them apart. A word that is the start of another keyword (`ext` and
// `extends`) can't be a part of this: because of the precedence, it would win against the longer one. Without
// the precedence, the token would lose against an identifier.
const one_token = (...literals) => token(prec(1, choice(...literals)));

// Tokens after a complete term, a list of binders, …
const END = $ => [
  $._close, $._unclosed, $._binders_end, $._interpolation_quote, alias($._neg_succ_close, '+1]'), alias($._triple_open, '⦃'), $._newline, $._dedent, $._alternatives_end, $._value_start, $._command_start, $._end_of_file, $._else, $._else_if, $._loop_do, $._else_bar, $._specification_name, $._given,
  ',', ';', alias($._let_semicolon, ';'), ':', ':=', '←', '<-', '|', '//', '=>', '↦', '<;>', 'then', 'else', 'with', 'from', 'generalizing', 'where', 'using', 'using!',
  'in', 'at', 'deriving', 'extends', 'termination_by', 'termination_by?', 'decreasing_by', 'finally',
  'partial_fixpoint', 'coinductive_fixpoint', 'inductive_fixpoint',
];

// Tokens that continue a term
const CONTINUATION = $ => [
  ...BINARY.map((_, i) => $[`_bin${i}`]), '|>.', $._cmp_op, 'matches', $._postfix_range,
];

// Tokens that start an argument
const ARGUMENT = $ => [
  $._plain_ident, $._scanned_ident, $.number, $.float, $.raw_string, '\'', '"', '`', '``', $._interp_open,
  $._dot, '¬', '!', '_', '?_', '?', '·', '.', '..', '@', 'λ_', '∞', 'Type', 'Prop', 'Sort', 'sorry',
  alias($._neg_succ_open, '-['), '⊥', '⊢', $._symbol, '↑', '↓', '#', $._coe, $._big_set_op, $._other_prefix_op, '*...', $._range_prefix, '*...*',
  $._lparen, $._tactic_lparen, $._lbracket, $._lbrace, $._fields_lbrace, $._update_lbrace, $._langle, $._lguillemet, $._lquotient, $._lfloor, $._lceil,
  alias($._inaccessible_open, '.('), $._llie, $._linner, $._lcorner, $._lnorm, alias($._array_open, '#['), $._antiquot_ident, $._antiquot_open, $._antiquot_obrack,
];

// Tokens that start a term which extends as far as possible
const LEAD = $ => [
  'fun', 'λ', '⇓', '⇓?', $._let_start, 'show', 'if', 'bif', 'match', 'match_expr',
  '∀', 'forall', 'Π', '∃', 'exists', 'Σ', "Σ'", alias($._big_op, $.operator), 'by', 'by?', 'do', 'do←', 'do<-', 'for', 'while', 'unless', 'try', 'return',
  'calc', 'open', 'set_option', $._prefix_keyword, 'nomatch', 'throwError', 'panic!', 'dbg_trace', 'throwErrorAt', $._trace, 'unsafe', 'private', $._prefix_tok,
  $._binder_lparen, $._binder_lbracket, $._binder_lbrace, $._lbraces, $._lstrict,
];

// Every token that can follow a name or binder
const ANY = $ => [
  ...END($), ...CONTINUATION($), ...ARGUMENT($), ...LEAD($), '&', '::', 'for', '%', $._more_binders,
];

/*
 * When tree-sitter recovers from an error, it only looks back 16 entries on the stack of the parser. If the
 * start of the command is further away than that, the rest of the file is one big error. That's why everything
 * in front of a body (`fun x =>`, `if a then`, …) is a rule of its own (`_*_head`), which is a single entry.
 */

/*
 * Blocks of terms, `do` elements, and tactics. All three have their own versions of `let`, `if`, `match`, …,
 * which only differ in what their branches are and in whether there is a rest that belongs to them.
 */
const KINDS = ['term', 'do', 'tactic'];
const by_kind = rules => Object.fromEntries(KINDS.flatMap(kind =>
  Object.entries(rules(kind, name => `_${kind}_${name}`)).map(([name, rule]) => [`_${kind}_${name}`, rule])));

export default grammar({
  name: 'lean',

  externals: $ => [
    $._scanned_ident, $.block_comment, $.doc_comment, $.module_doc_comment, $.raw_string,
    $._name_antiquot, // `$x:ident`, `$(…)` as a single token, in place of a name
    // Brackets
    $._lparen, $._lbracket, $._lbrace, $._lbraces, $._lstrict, $._langle, $._lguillemet, $._lquotient,
    $._lfloor, $._lceil, $._llie, $._linner, $._lcorner, $._lnorm,
    $._immediate_lparen, $._immediate_lbracket,
    $._triple_open,   // `⦃P⦄ x ⦃Q⦄`
    $._neg_succ_open, $._neg_succ_close, // `-[n+1]`
    $._quoted_lparen, // `` `($[…]? def) ``
    $._binder_lparen, $._binder_lbracket, $._binder_lbrace, // `(x : α) → …`
    $._config_lparen, // `(priority := high)`
    $._tactic_lparen, // `(discharger := simp; rfl)`
    $._fields_lbrace, $._update_lbrace, // `{ x := 1 }`, `{ s with x := 1 }`
    $._close,
    // Blocks and commands. These tokens are empty.
    $._indent,       // a deeper line starts a term
    $._items_start,  // a deeper line starts a list of items
    $._dedent,       // ends either kind of block
    $._newline,      // next item of the enclosing block
    $._block_start,  // a block whose column is that of the next token, on this line or a later one
    $._calc_start,   // the same for the steps of a `calc`; its first step doesn't have to be in the column of the others
    $._fields_start, // the same for the fields after `{` or `with`
    $._command_start,
    $._end_of_file,  // after the last command
    // Empty tokens that only tell the scanner where the parser is
    $._in_paren, $._in_bracket, $._in_brace, // after a bracket that is a part of another token, like `@[`
    $._head_start, $._head_end, // of a quantifier or `match`, where a `,` doesn't belong to anything around it
    $._if_start, $._if_let_start, $._try_start, $._loop_start, // after `if`, `try`, and `for`
    $._let_semicolon,           // the `;` after a `let` in a term
    $._let_start,               // before a `let` in a term, whose rest can be on the next line
    $._signature_start, $._value_start, // after the name of a declaration, and before its value
    $._alternatives_start,      // before the first `|`
    $._alternatives_end,        // before a `|` that belongs to something else
    $._rec,                     // the `rec` of `let rec`
    $._name_start, $._pattern_start, // what follows a `let`
    $._no_arrow,                // never returned: an operand, so `(b : β)` in it isn't a part of `(b : β) → γ`
    $._binders_start, $._binders_end, // around the binders of a `fun` or quantifier, which can be patterns
    $._more_binders,            // never returned: after a binder, there can be more of them
    $._antiquot_kind,           // never returned: after `$x`, there can be a `:kind`
    $._op_lbracket, $._op_llie, // the index of an operator
    $._do_lbrace,               // `do { x; y }`
    $._inaccessible_open,       // `.(x)`
    $._term_expected,           // never returned: after a `:` or `:=`, where the term can be missing
    $._argument_expected,       // never returned: after the name of a tactic like `exact`
    $._block_number,            // never returned: before the block of a tactic, there can be a number
    $._tactic_name,             // never returned: after the name of a tactic that can have alternatives
    $._message_expected,        // never returned: a string here can have `{…}` in it
    $._message_start,           // before the first argument of `throwErrorAt`
    $._pattern_bar,             // never returned: a `|` that belongs to a pattern
    $._command_expected,        // never returned: a command can follow without a `_command_start`
    // Keywords whose meaning depends on what is open
    $._else, $._else_if, // the `else` in `else if`, where the `if` isn't the start of a block
    $._loop_do,  // the `do` of a loop
    $._given, $._specification_name, // `given`, `requires`, `ensures`, … after the type of a declaration, `invariant` and `decreasing` before the `do` of a loop
    $._else_bar, // the `|` in `let some x := e | return`
    $._dot,      // a `.` that stands for an argument, like in `(. < .)`
    $._interpolation_quote,
    $._percent,  // the end of a name like `decl_name%`
    $._term_tactic, $._induction_tactic, $._block_tactic, // the names of tactics whose argument is a term, or a tactic block
    // Error recovery
    $._unclosed,          // in place of a closing bracket
    $._missing_close,     // never returned, see `close`
    $._abandoned_item,    // in place of the rest of an item in a block
    $._abandoned_command, // in place of the rest of a command
    $._never,             // never returned, see "Follow sets"
    $.error_sentinel,
  ],
  extras: $ => [/[ \t\r\n]/, $.line_comment, $.block_comment, $.doc_comment, $.module_doc_comment, $.token_antiquotation],
  word: $ => $._plain_ident,
  // Every rule needs states of its own and a column in the parse table, so these are cheaper without it. The
  // heads (`_*_head`) and what else is needed for error recovery must not be here, see above.
  inline: $ => [
    ...BINARY.flatMap((op, i) => op[3].length > 0 && !hasIndex(op) ? [$[`_bin${i}`]] : []), $._entails, $._postfix_range, $._repetition_op,
    $._rbraces, $._rguillemet, $._rcorner, $._rlie, $._rfloor, $._rceil, $._rinner, $._rnorm,
    $._nothing, $._any, $._argument, $._expected_type, $._modifier, $._binder_ident, $._bracketed_binder, $._level, $._precedence, $._syntax_atom,
    $._commands, $._command, $._quotable_command, $._quotation, $._quoted, $._splice, $._show, $._let_expr, $._loop_body,
    $._term_equations, $._do_equations, $._tactic_equations, $._do_alternatives,
    $._tactic_argument, $._other_tactic, $._clause, $._rcases_pattern, $._rcases_patterns,
  ],

  rules: {
    module: $ => seq(optional('module'), optional('prelude'), repeat($.import), optional($._commands)),
    _commands: $ => seq(repeat1(seq($._command_start, choice($._command, seq($._abandoned_command, optional($._command))))), $._end_of_file),
    import: $ => seq(optional('public'), optional('meta'), 'import', optional('all'), field('name', $.identifier)),

    /* ===== commands ===== */
    _command: $ => choice(
      $._quotable_command, $.hash_command, $.mutual, $.variable, $.universe, $.open, $.export, $.set_option,
      $.deriving_command, alias($._custom_declaration, $.declaration),
    ),
    _quotable_command: $ => choice($.declaration, $.namespace, $.section, $.end, $.attribute_command, dead_end($, $._quotable_follow)),
    _quotable_follow: $ => follow($, $._quotable_command, $._command_start, $._end_of_file, $._close, $._unclosed),
    _in: $ => seq('in', field('body', choice($._command, $._antiquotation))),
    // `#check`, `#eval`, …
    hash_command: $ => prec.right(seq(field('name', alias($._hash_name, $.identifier)),
      optional(choice(field('argument', $._body), seq(alias($._print, $.identifier), field('argument', $._arg)))), optional($._in))),
    _hash_name: _ => token(/#[a-z][a-zA-Z_]*[!?]?/),
    _print: _ => one_token('axioms', 'equations', 'eqns', 'instances', 'sig', 'raw'),
    namespace: $ => seq('namespace', field('name', $._name)),
    section: $ => prec.right(seq(optional($._prefix), 'section', optional(field('name', $.identifier)))),
    end: $ => prec.right(seq('end', optional(field('name', $._name)))),
    mutual: _ => 'mutual',
    variable: $ => prec.right(seq(choice('variable', 'omit', 'include'), $._binders, optional($._in))),
    universe: $ => prec.right(seq(choice('universe', 'universes'), repeat1(field('name', $.identifier)))),
    open: $ => prec.right(seq($._open, optional($._in))),
    _open: $ => prec.right(seq('open', choice(
      $._antiquotation,
      seq(field('namespace', $.identifier), enclosed($, '(', repeat1(field('only', $.identifier)))),
      seq('scoped', repeat1(field('scoped', $.identifier))),
      seq(repeat1(field('namespace', $.identifier)), optional(choice(
        seq('hiding', repeat1(field('hiding', $.identifier))),
        seq('renaming', sep1($.renaming, ',')))))))),
    renaming: $ => seq(field('name', $.identifier), choice('→', '->'), field('new_name', $.identifier)),
    export: $ => seq('export', field('namespace', $.identifier), enclosed($, '(', repeat1(field('only', $.identifier)))),
    set_option: $ => prec.right(seq($._set_option, optional($._in))),
    _set_option: $ => seq('set_option', field('name', $.identifier), field('value', choice($.identifier, $.number, $.string))),
    attribute_command: $ => prec.right(seq('attribute', enclosed($, '[', sep1($.attribute, ',')), repeat1(field('target', $._name)), optional($._in))),
    deriving_command: $ => seq('deriving', optional('noncomputable'), 'instance', sep1(field('class', $._arg), ','), 'for', sep1(field('target', $._name), ',')),

    /* ----- declarations ----- */
    declaration: $ => seq(optional($._prefix), choice(
      $._command_expected, $.def, $.theorem, $.example, $.instance, $.axiom, $.opaque, $.structure, $.class_abbreviation, $.inductive, $.alias,
      $.initialize, $.notation, $.syntax_definition, $.macro, $.macro_rules, $.elab, $.elab_rules, $.syntax_category, $.simproc,
      $.unification_hint, $.grind_pattern)),
    _custom_declaration: $ => seq(optional($._prefix), $.custom_command),
    _prefix: $ => choice(seq($.attributes, optional($.modifiers)), $.modifiers),
    // In places where `local` can be a name
    _item_prefix: $ => choice(seq($.attributes, optional(alias($._item_modifiers, $.modifiers))), alias($._item_modifiers, $.modifiers)),
    _item_modifiers: $ => repeat1($._modifier),
    _modifier: _ => choice('public', 'private', 'protected', 'meta', 'noncomputable', 'partial', 'nonrec', 'unsafe'),
    modifiers: $ => repeat1(choice($._modifier, 'local',
      prec.right(seq('scoped', optional(enclosed($, '[', field('namespace', $.identifier))))))),
    attributes: $ => seq('@[', $._in_bracket, sep1($.attribute, ','), close($, '[')),
    attribute: $ => seq(optional(choice('scoped', 'local')), optional('-'), field('name', choice($.identifier, $._antiquotation)), repeat($._any)),

    // Something whose syntax we don't know
    _any: $ => choice(field('argument', $._arg), alias($._any_op, $.operator)),
    _any_op: $ => choice('+', '-', '*', '%', '→', '↔', '←', prec(-1, '↓'), prec(-1, '↑'), '!', '<|>', '&&', '||', $._cmp_op),

    _antiquotation: $ => alias($._name_antiquot, $.antiquotation),
    _name: $ => prec(1, choice($.identifier, $._antiquotation)),
    _type: $ => choice(prec.right(seq(':', optional(choice(field('type', $._term), $._term_expected)))), dead_end($, $._type_follow)),
    _type_follow: $ => follow($, $._type, $._after_end),

    _universes: $ => seq(token.immediate('.{'), $._in_brace, sep1(field('universe', $._universe), ','), close($, '{')),
    _signature: $ => choice(prec.right(seq(field('name', $._name), $._signature_start, optional($._universes), optional(field('binders', $.binders)), optional($._type))), dead_end($, $._signature_follow)),
    _signature_follow: $ => follow($, $._signature, $._after_end, '<|>', '..'),
    // Without a value, or with one that isn't a term
    _plain_signature: $ => choice(prec.right(seq(field('name', $._name), optional($._universes), optional(field('binders', $.binders)), optional($._type))), dead_end($, $._plain_signature_follow)),
    _plain_signature_follow: $ => follow($, $._plain_signature, $._after_end, '<|>', '..'),
    // `(priority := high)`
    config: $ => seq(alias($._config_lparen, '('), field('name', $.identifier), ':=', field('value', $._config_value), close($, '(')),
    _config_value: $ => choice($.identifier, $.number, $._antiquotation, alias($._priority, $.binary_operation)),
    _priority: $ => prec.left(seq(field('left', $._config_value), field('operator', choice('+', '-')), field('right', $._config_value))),
    _term_config: $ => seq(alias($._config_lparen, '('), field('name', $.identifier), ':=', field('value', $._term), close($, '(')),

    // The value isn't optional in Lean, nor what follows the `:` and `:=`, but they are missing while they are typed.
    def: $ => prec.right(seq(choice('def', 'abbrev'), $._signature, repeat($.specification), optional($._value), optional($._deriving))),
    theorem: $ => prec.right(seq(choice('theorem', 'lemma'), $._signature, optional($._value))),
    example: $ => prec.right(seq('example', $._signature_start, optional(field('binders', $.binders)), optional($._type), optional($._value))),
    instance: $ => prec.right(seq('instance', $._instance_head, optional($._value))),
    _instance_head: $ => seq($._signature_start, repeat($.config), optional(seq(field('name', $._name), optional($._universes))), optional(field('binders', $.binders)), $._type),
    axiom: $ => seq('axiom', $._plain_signature),
    opaque: $ => prec.right(seq('opaque', $._signature, optional($._value))),
    alias: $ => seq('alias', field('name', choice($._name, $.anonymous_constructor)), ':=', field('value', $._term)),

    _value: $ => choice($._declaration_value, dead_end($, $._value_follow)),
    _value_follow: $ => follow($, $._declaration_value, $._after_end, '<|>', '..'),
    _value_sign: $ => seq($._value_start, ':='),
    _declaration_value: $ => prec.right(seq(
      choice(prec.right(seq($._value_sign, optional(choice(field('body', $._body), $._term_expected)))), seq($._value_start, choice($._term_alternatives, $.where_fields))),
      repeat(choice($.where_declarations, $.termination_by, $.decreasing_by, $.fixpoint)))),
    termination_by: $ => prec.right(seq(choice('termination_by', 'termination_by?'), optional('structural'),
      optional($._measure))),
    _measure: $ => prec.right(choice(field('measure', $._term), seq(field('binders', $._term), '=>', field('measure', $._term)))),
    decreasing_by: $ => prec.right(seq('decreasing_by', optional(field('body', $._tactic_block)))),
    fixpoint: $ => prec.right(seq(choice('partial_fixpoint', 'coinductive_fixpoint', 'inductive_fixpoint'), optional(seq('monotonicity', $._term)))),
    _deriving: $ => prec.right(seq('deriving', sep1(seq(optional($.attributes), field('deriving', $._term)), ','))),

    // `where x := 1 …`
    where_fields: $ => prec.right(seq('where', optional(choice(
      alias($._where_field, $.field_assignment), seq($._items_start, sep1(choice(alias($._where_field, $.field_assignment), $._abandoned_item), choice(';', $._newline)), $._dedent))))),
    _where_field: $ => prec.right(seq(optional($.attributes), $._signature, optional(seq($._value_start, choice($._assigned, $._term_alternatives))))),
    where_declarations: $ => prec.right(seq('where', optional(choice($.local_definition, seq($._items_start, sep1(choice($.local_definition, $._abandoned_item), $._newline), $._dedent))),
      optional(seq('finally', optional(choice($._tactic_block, $._finally_alternatives)))))),
    // `where finally⏎  | spec => simp`
    _finally_alternatives: $ => prec.right(seq($._alternatives_start, repeat1(alias($._finally_alternative, $.alternative)), optional($._alternatives_end))),
    _finally_alternative: $ => prec.right(seq($._alternative_head, field('body', $._tactic_block))),
    local_definition: $ => prec.right(seq(optional($._prefix), $._signature, $._value)),

    structure: $ => prec.right(seq(choice('structure', 'class', 'configuration'), $._plain_signature, optional($._extends), optional($._structure_body), optional($._deriving))),
    class_abbreviation: $ => prec.right(seq('class', 'abbrev', $._plain_signature, ':=', sep1(field('class', $._term), ','))),
    _extends: $ => seq('extends', sep1(seq(optional(prec(1, seq($.identifier, ':'))), field('extends', $._term)), ','), optional($._type)),
    _structure_body: $ => prec.right(seq(choice('where', ':='), optional(choice(
      $._fields_line,
      seq(alias($._structure_constructor, $.constructor), $._fields_line),
      seq(alias($._structure_constructor, $.constructor), optional(seq($._items_start, sep0(choice($._fields_line, $._abandoned_item), $._newline), $._dedent))),
      seq($._items_start, choice(
        seq(alias($._structure_constructor, $.constructor), optional(choice(
          $._fields_line,
          seq($._newline, sep0(choice($._fields_line, $._abandoned_item), $._newline)),
          seq($._items_start, sep0(choice($._fields_line, $._abandoned_item), $._newline), $._dedent)))),
        sep0(choice($._fields_line, $._abandoned_item), $._newline)), $._dedent))))),
    // `(x : A) (y : B)`
    _fields_line: $ => prec.right(seq($.field, repeat(alias($._bracketed_field, $.field)))),
    _bracketed_field: $ => choice(bound($, '(', $._field), bound($, '[', $._field), bound($, '{', $._field)),
    _structure_constructor: $ => seq(optional($._item_prefix), field('name', $.identifier), '::'),
    _field: $ => prec.right(seq(repeat1(field('name', $._binder_ident)), optional(field('binders', alias($._field_binders, $.binders))), optional($._type),
      optional(seq(':=', field('default', $._body))))),
    field: $ => prec.right(seq(optional($._item_prefix), choice($._field, $._bracketed_field))),
    inductive: $ => prec.right(seq(choice('inductive', 'coinductive', seq('class', 'inductive')), $._plain_signature,
      optional(seq(choice('where', ':='), repeat($._antiquotation))), repeat($.constructor), optional($.computed_fields), optional($._deriving))),
    constructor: $ => prec.right(seq('|', optional($._item_prefix), $._plain_signature)),
    computed_fields: $ => seq('with', $._items_start, sep1(alias($._where_field, $.field), $._newline), $._dedent),

    initialize: $ => prec.right(seq(choice('initialize', 'builtin_initialize'), optional(seq($._name_start, field('name', $.identifier), $._type, choice('←', '<-'))), field('body', $._do_block))),
    grind_pattern: $ => prec.right(seq('grind_pattern', optional(enclosed($, '[', $.identifier)), field('name', $.identifier), '=>', sep1(field('pattern', $._term), ','),
      optional(seq('where', $._items_start, sep1(choice($._term, alias($._grind_constraint, $.keyword_application)), choice(';', $._newline)), $._dedent)))),
    _grind_constraint: $ => seq(field('name', alias(one_token('guard', 'check'), $.identifier)), field('argument', $._term)),
    unification_hint: $ => prec.right(seq('unif_hint', optional(field('name', $._name)), optional(field('binders', $.binders)),
      'where', sep0($._term, choice(',', ';')))),
    simproc: $ => seq($._simproc_head, bound($, '(', field('pattern', $._term)), ':=', field('body', $._body)),
    _simproc_head: $ => seq(choice(...['', 'd', 'cbv_', 'builtin_', 'builtin_d', 'builtin_cbv_'].flatMap(x => [`${x}simproc`, `${x}simproc_decl`])),
      optional(choice('↓', '↑', field('phase', $.identifier))), optional(enclosed($, '[', sep1($.identifier, ','))), field('name', $._name)),
    // A command that is defined in Lean, or that we don't know
    custom_command: $ => choice(
      prec.right(seq(field('name', $.identifier), repeat(choice($._any, ',', '|', 'in', 'for', 'at', 'with', 'by', 'from', '@', alias($._bin22_tok, $.operator))), optional($._type),
        optional(choice(seq(choice(':=', '=>'), field('body', $._body)), $.where_fields, field('body', $.do))))),
      seq(field('name', alias(one_token('run_cmd', 'run_elab', 'run_meta'), $.identifier)), field('body', $._do_block))),

    /* ----- syntax ----- */
    _precedence: $ => seq(token.immediate(':'), field('precedence', $._level)),
    _level: $ => choice($.number, $.identifier, $._antiquotation),
    notation: $ => seq(field('kind', choice('infix', 'infixl', 'infixr', 'prefix', 'postfix', 'notation', 'notation3')),
      optional($._precedence), repeat($.config), repeat1(field('item', $._syntax_item)), choice('=>', '↦'), field('body', $._term)),
    // (not just `syntax`: node-tree-sitter has a class for every node, and `SyntaxNode` is one of its own)
    syntax_definition: $ => prec.right(seq('syntax', optional($._precedence), repeat($.config), choice(
      seq(field('name', $.identifier), ':=', repeat1(field('item', $._syntax_item))),
      seq(repeat1(field('item', $._syntax_item)), $._category)))),
    _category: $ => seq(':', field('category', $._name)),
    syntax_category: $ => seq('declare_syntax_cat', field('name', $.identifier), optional($.config)),
    macro: $ => seq('macro', $._macro_head, $._arrow_body),
    elab: $ => seq('elab', $._macro_head, optional($._expected_type), $._arrow_body),
    _macro_head: $ => seq(optional($._precedence), repeat($.config), repeat(field('item', $._syntax_item)), $._category),
    _expected_type: $ => seq('<=', field('expected_type', $.identifier)),
    macro_rules: $ => prec.right(seq('macro_rules', repeat($.config), $._term_alternatives)),
    elab_rules: $ => prec.right(seq('elab_rules', repeat($.config), optional(seq($._category, optional($._expected_type))), $._term_alternatives)),
    _syntax_item: $ => choice($._syntax_atom, $.syntax_repetition, $.syntax_choice),
    _syntax_atom: $ => choice($.string, $.nonreserved_symbol, $.identifier, $._antiquotation, $.syntax_binding, $.syntax_group),
    syntax_group: $ => prec.right(seq(choice(alias($._lparen, '('), seq(field('name', $.identifier), alias($._immediate_lparen, '('))),
      choice(sep1(repeat1($._syntax_item), choice(',', '=>', ':=')), '...'), close($, '('))),
    // `x:term`, `term:max`, `x:(…)`, `a:50`, `x:50:(scoped y => z)`
    syntax_binding: $ => prec.right(seq(field('name', $.identifier), token.immediate(':'), field('syntax', choice($._level, $.string, $.nonreserved_symbol, $.syntax_group, alias($._repeated_group, $.syntax_repetition))), optional(choice(seq($._precedence, repeat($._repetition_op)), seq(token.immediate(':'), field('syntax', $.syntax_group)))))),
    _repeated_group: $ => prec.right(1, seq(choice($.identifier, $.syntax_group), repeat1($._repetition_op))),
    _repetition_op: $ => alias(choice(...['*', '?', '+', ',*', ',+', ',*,?', ',+,?'].map(x => token.immediate(x)), '?'), $.operator),
    syntax_repetition: $ => prec.left(seq($._syntax_atom, repeat1($._repetition_op))),
    syntax_choice: $ => prec.right(seq(choice($._syntax_atom, $.syntax_repetition), '<|>', $._syntax_item)),
    nonreserved_symbol: $ => seq(choice('&', '!'), choice($.string, $.identifier, $.syntax_group)),

    /* ===== binders ===== */
    _binder_ident: $ => choice($.identifier, $.hole, $._antiquotation),
    binders: $ => $._binders,
    _binders: $ => choice(prec.right(repeat1($._binder)), dead_end($, $._binders_follow)),
    _binders_follow: $ => follow($, $._binders, $._after_end, '<|>', '..'),
    _binder: $ => choice($._binder_ident, $._bracketed_binder, dead_end($, $._binder_follow)),
    _binder_follow: $ => follow($, $._binder, $._after_end, $._plain_ident, $._scanned_ident, '_', $._name_antiquot,
      $._binder_lparen, $._binder_lbracket, $._binder_lbrace, $._lbraces, $._lstrict),
    _bracketed_binders: $ => prec.right(repeat1($._bracketed_binder)),
    _field_binders: $ => prec.right(seq($._bracketed_binder, repeat($._binder))),
    _bracketed_follow: $ => follow($, $._bracketed_binder, ...ANY($)),
    _bracketed_binder: $ => choice(dead_end($, $._bracketed_follow), $.explicit_binder, $.implicit_binder, $.strict_implicit_binder, $.instance_binder),
    _binder_names: $ => repeat1(field('name', $._binder_ident)),
    explicit_binder: $ => bound($, '(', $._binder_names, optional($._type), optional($._default)),
    _default: $ => seq(':=', field('default', $._term)),
    implicit_binder: $ => bound($, '{', $._binder_names, optional($._type), optional($._default)),
    strict_implicit_binder: $ => choice(enclosed($, '⦃', $._binder_names, optional($._type)), enclosed($, '{{', $._binder_names, optional($._type))),
    instance_binder: $ => bound($, '[', optional(prec(1, seq(field('name', $.identifier), ':'))), field('type', $._term)),
    // Binders of `fun` and quantifiers can also be patterns.
    _patterns: $ => prec.right(repeat1($._pattern)),
    _pattern: $ => choice($._arg, $._bracketed_binder, dead_end($, $._pattern_follow)),
    _pattern_follow: $ => follow($, $._pattern, $._binder_lparen, $._binder_lbracket, $._binder_lbrace, $._lbraces, $._lstrict),

    /* ===== terms ===== */
    _term: $ => choice($._lead_term, $._op_term, dead_end($, $._term_follow)),
    _term_follow: $ => follow($, $._term, $._after_end),
    _lead_term: $ => choice($._lead_plain, alias($._lead_percent_macro, $.percent_macro), dead_end($, $._lead_term_follow)),
    _lead_plain: $ => choice($._lead_common, alias($._term_let, $.let), alias($._term_have, $.have), alias($._term_suffices, $.suffices),
      alias($._term_if, $.if), alias($._term_match, $.match), alias($._term_open, $.open), alias($._term_set_option, $.set_option),
      alias($._term_statement, $.keyword_application)),
    _lead_term_follow: $ => follow($, $._lead_term, $._after_end, $._after_continuation, $._after_argument, $._after_lead),
    _lead_follow: $ => follow($, $._lead_common, $._after_end, $._after_continuation, $._after_argument, $._after_lead),
    _lead_common: $ => choice(dead_end($, $._lead_follow), $.fun, $.show, $.forall, $.exists, $.sigma, $.big_operator, $.dependent_arrow, $.by, $.do, $.for, $.while, $.unless, $.try,
      $.return, $.calc, alias($._explicit_lead, $.explicit), alias($._block_operation, $.binary_operation)),
    // `do { x; y } >>= z`, `by decide <| x`
    _block_operation: $ => prec.right(1, seq(field('left', choice($.do, $.by, $.show)), field('operator', $._any_binary), field('right', $._term))),
    _op_term: $ => choice(prec(-1, $._max_term), alias($._not, $.unary_operation), $.application, $.binary_operation, $.unary_operation, $.matches, $.pipe_projection, $.dependent_product, $.triple, dead_end($, $._op_follow)),
    _op_follow: $ => follow($, $._op_term, $._after_end, $._after_argument, $._after_lead),
    // A term that can be an argument
    _max_term: $ => choice($._term_atom, $.projection, $.index, $.universe_instantiation, alias($._postfix, $.unary_operation), alias($._bit_vector, $.binary_operation), $.named_pattern),
    _term_atom: $ => choice(
      $.identifier, $.number, $.float, $.char, $.string, $.raw_string, $.interpolated_string, $.name_literal, $.hole, $.synthetic_hole,
      $.dot_identifier, $.sort, $.symbol, $.sorry, $.cdot, $.unit, $.parenthesized, $.tuple, $.type_ascription, $.named_argument, $.operator_section,
      $.anonymous_constructor, $.assumption_term, $.bracket_notation, alias($._neg_succ, $.bracket_notation), $.list, $.array, $.range, $.structure_instance, $.set, $.set_builder, $.subtype,
      $.ellipsis, $.antiquotation, $.explicit, $.quotation, $.percent_macro, $.inaccessible, alias($._prefix_atom, $.unary_operation), alias(choice('λ_', '∞'), $.identifier)),

    application: $ => prec.right(seq(field('function', $._max_term), repeat1(field('argument', $._argument)))),
    _argument: $ => choice($._max_term, $._lead_argument),
    _lead_argument: $ => choice(alias($._not, $.unary_operation), $.fun, $.do, $.for, $.while, $.unless, $.try, alias($._explicit_lead, $.explicit)),
    // An argument that isn't a part of an application
    _arg: $ => choice(prec(PREC.app + 1, $._max_term), dead_end($, $._arg_follow)),
    _arg_follow: $ => follow($, $._max_term, $._after_end, $._after_continuation, $._after_argument, $._after_lead),
    projection: $ => prec.left(PREC.max, seq(field('term', $._max_term), token.immediate('.'), field('field', choice($.identifier, $.number, $._antiquotation)))),
    universe_instantiation: $ => prec.left(PREC.max, seq(field('term', $._max_term), $._universes)),
    _postfix: $ => prec.left(PREC.max, seq(field('operand', $._max_term), field('operator', alias($._postfix_tok, $.operator)))),
    _postfix_tok: _ => token(choice(re(`\\u207b?[\\u00b2\\u00b3\\u00b9\\u2070-\\u207a\\u207c-\\u207f\\u1d2c-\\u1d61\\u1d9b-\\u1dbf\\u02b0-\\u02b8]+`), '⁻', re('[†✝ᗮ♯♭ˣ₊✶]'), '⟧\'')),
    index: $ => prec.left(PREC.max, seq(field('term', $._max_term), alias($._immediate_lbracket, '['),
      choice(sep1(field('index', $._term), choice(',', ';')), $.slice), close($, '['),
      optional(choice(token.immediate('?'), token.immediate('!'), seq(token.immediate("'"), field('proof', $._arg)))))),
    slice: $ => $._slice,
    _slice: $ => seq(optional(field('start', $._term)), ':', optional(field('stop', $._term)), optional(seq(':', field('step', $._term)))),
    named_pattern: $ => prec.right(PREC.max, seq(field('name', $.identifier), token.immediate('@'), optional(prec(1, seq(field('proof', $.identifier), choice(':', token.immediate(':'))))), field('pattern', $._arg))),

    dot_identifier: $ => seq('.', field('name', choice($.identifier, $._antiquotation))),
    ellipsis: _ => '..',
    // A pattern that follows from the others: `.(x)`
    inaccessible: $ => seq(alias($._inaccessible_open, '.('), field('pattern', $._term), close($, '(')),
    percent_macro: $ => seq(field('name', $.identifier), alias($._percent, '%')),
    _lead_percent_macro: $ => prec.right(1, seq(field('name', $.identifier), alias($._percent, '%'), field('argument', $._lead_plain))),
    explicit: $ => prec(PREC.max, seq('@', field('term', choice($.identifier, alias($._explicit_universes, $.universe_instantiation), $.dot_identifier, $.parenthesized, $.antiquotation, $.hole)))),
    _explicit_universes: $ => prec(PREC.max + 1, seq(field('term', $.identifier), $._universes)),
    _explicit_lead: $ => prec(PREC.max, seq('@', field('term', choice($.fun, alias($._term_match, $.match))))),
    hole: _ => '_', synthetic_hole: $ => choice('?_', seq('?', field('name', choice($.identifier, $._antiquotation)))), cdot: $ => choice('·', alias($._dot, '.')), sorry: _ => 'sorry',
    symbol: $ => choice('⊥', '⊢', $._symbol),
    _symbol: _ => one_token('⊤', '∅', '⋯', '✓'),
    sort: $ => choice('Prop', prec.right(PREC.max + 1, seq(choice('Type', 'Sort'), optional(field('level', choice(alias($._max_level, $.application), $.identifier, $.hole, $.number, '*', alias($._sort_level, $.parenthesized))))))),
    _sort_level: $ => enclosed($, '(', $._universe),
    // `Type max u v`
    _max_level: $ => prec.right(seq(field('function', alias(one_token('max', 'imax'), $.identifier)),
      repeat1(field('argument', choice($.identifier, $.hole, $.number, $._antiquotation, alias($._sort_level, $.parenthesized)))))),
    _universe: $ => choice($.identifier, $.hole, $.number, $._antiquotation, alias($._max_level, $.application), alias($._sort_level, $.parenthesized), alias($._level_sum, $.binary_operation)),
    _level_sum: $ => prec.left(seq(field('left', $._universe), field('operator', '+'), field('right', $.number))),

    unit: $ => enclosed($, '('),
    parenthesized: $ => enclosed($, '(', $._term),
    tuple: $ => enclosed($, '(', $._term, $._more_terms),
    _more_terms: $ => prec.right(seq(repeat1(seq(',', $._term)), optional(','))),
    type_ascription: $ => enclosed($, '(', field('term', $._term), ':', optional(field('type', $._term))),
    named_argument: $ => choice(enclosed($, '(', prec(1, seq(field('name', $.identifier), ':=')), field('value', $._term), optional($._more_terms)),
      // The value is a block of tactics: `(discharger := simp; rfl)`
      seq(alias($._tactic_lparen, '('), field('name', $.identifier), ':=', field('body', $._tactic_block), close($, '('))),
    // `(↑)`
    operator_section: $ => enclosed($, '(', choice('↑', '↓', alias($._coe, $.operator))),
    anonymous_constructor: $ => enclosed($, '⟨', sep0(seq($._term, optional($._type)), ','), optional(',')),
    assumption_term: $ => enclosed($, '‹', $._term),
    // The meaning of these is defined in libraries.
    bracket_notation: $ => choice(
      ...['⟦', '⌊', '⌈', '‖', '⁅', '⟪', '⌜'].map(x => enclosed($, x, terms($), ...(x === '⟦' ? [optional($._type)] : [])))),
    list: $ => enclosed($, '[', sep0(choice($._term, $.star, $.rule), ','), optional(',')),
    star: _ => prec(-1, '*'),
    // `⦃P⦄ x ⦃Q⦄`
    triple: $ => seq(alias($._triple_open, '⦃'), field('precondition', $._term), close($, '⦃'), optional(alias($._term_config, $.config)), field('program', $._term),
      alias($._triple_open, '⦃'), field('postcondition', $._term), optional(seq(';', field('exceptions', $._term))), close($, '⦃')),
    // `-[n+1]`
    _neg_succ: $ => seq(alias($._neg_succ_open, '-['), $._term, alias($._neg_succ_close, '+1]')),
    // An element of the list of a tactic like `grind` that has a modifier
    rule: $ => prec.right(seq(choice('=', '→', '=>', alias($._cmp_tok, $.operator), alias($._other_op, $.operator)), optional($._term))),
    range: $ => enclosed($, '[', $._slice),
    _array_open: _ => token(/#[a-z]*\[/),
    array: $ => seq(alias($._array_open, '#['), $._in_bracket, terms($), close($, '[')),

    // The scanner tells apart what follows a `{`.
    structure_instance: $ => choice(
      seq(alias($._fields_lbrace, '{'), $._fields, optional($._type), close($, '{')),
      seq(alias($._update_lbrace, '{'), sep1(field('source', $._term), ','), 'with', optional($._fields), optional($._type), close($, '{'))),
    _fields: $ => seq($._fields_start, sep0(choice(seq($.field_assignment, optional($.ellipsis)), $.ellipsis, $._abandoned_item), choice(',', $._newline, seq(',', $._newline))), optional(','), $._dedent),
    field_assignment: $ => prec.right(seq($._field_head, optional(choice($._assigned, seq($._value_start, $._term_alternatives))))),
    _field_head: $ => prec.right(seq(field('name', $._field_name), optional(field('binders', $.binders)), optional($._type))),
    _field_name: $ => choice($._name, $.number, alias($._field_path, $.index), alias($._field_projection, $.projection), alias($._field_index, $.list)),
    _field_index: $ => enclosed($, '[', $._term),
    _field_path: $ => prec.left(seq(field('term', choice($.identifier, alias($._field_path, $.index), alias($._field_projection, $.projection))),
      alias($._immediate_lbracket, '['), field('index', $._term), close($, '['))),
    _field_projection: $ => prec.left(seq(field('term', choice(alias($._field_path, $.index), alias($._field_projection, $.projection))),
      token.immediate('.'), field('field', choice($.identifier, $.number)))),
    // Also a structure instance if all fields are punned: `{ x, y }`
    set: $ => enclosed($, '{', terms($), optional($._type)),
    set_builder: $ => enclosed($, '{', field('binder', $._term), optional($._type), '|', field('predicate', $._term)),
    subtype: $ => enclosed($, '{', field('binder', $._term), optional($._type), '//', field('predicate', $._term)),

    antiquotation: $ => prec.right(seq(
      $._antiquot_head,
      optional(choice(seq(token.immediate(':'), field('kind', $.identifier), optional(token.immediate('.'))), $._antiquot_kind)),
      optional(alias($._antiquot_op, $.operator)))),
    _antiquot_head: $ => choice(field('name', alias($._antiquot_ident, $.identifier)), seq($._antiquot_open, $._in_paren, $._term, close_here($, '(')), $._splice),
    _antiquot_op: _ => choice(...['?', '*', '+', ',*', ',+', ',*,?'].map(x => token.immediate(x)), token.immediate(choice(',?', ';*', '|*'))),
    _splice: $ => seq($._antiquot_obrack, $._in_bracket, repeat1($._quoted), close_here($, '[')),
    _antiquot_ident: _ => token(seq(/\$+/, /[A-Za-z_α-ωΑ-Ω][A-Za-z_α-ωΑ-Ω0-9₀-₉'!?]*/)),
    _antiquot_open: _ => token(seq(/\$+/, '(')),
    _antiquot_obrack: _ => token(seq(/\$+/, '[')),
    token_antiquotation: _ => token(seq('%$', /[A-Za-z_α-ωΑ-Ω][A-Za-z_α-ωΑ-Ω0-9₀-₉'!?]*/)),
    // The content of a quotation, or of a part of one that is repeated
    _quoted: $ => choice($.identifier, $.antiquotation, $.string, $.raw_string, $.interpolated_string, $.char, $.number, $.float, $.name_literal, $.quotation,
      ',', ';', ':', ':=', '=>', '|', '|>.', '..', '_', '?', '@', '·', '.', token.immediate('.'), alias($._quoted_op, $.operator), alias($._quoted_group, $.token_group)),
    _quoted_op: $ => choice('=', '←', '<-', '↦', '<;>', '!', '&', '↑', '↓', '⊢', '#', '¬', '∀', '∃', '//', ...BINARY.map((_, i) => $[`_bin${i}`]), $._cmp_tok, $._other_op),
    _quoted_group: $ => choice(...['(', '[', '{', '⟨', '⦃', '⌜', '⟦', '‹'].map(x => enclosed($, x, repeat($._quoted))), seq('@[', $._in_bracket, repeat($._quoted), close($, '[')),
      seq(alias($._array_open, '#['), $._in_bracket, repeat($._quoted), close($, '['))),
    quotation: $ => seq(choice('`', '``'), choice($._quotation, seq(alias($._quoted_lparen, '('), repeat($._quoted), close($, '(')))),
    _quotation: $ => seq(alias($._immediate_lparen, '('), choice(
      $._term, sep1($._quotable_command, $._command_start),
      seq(prec(1, seq(field('category', alias(choice(one_token('tactic', 'tacticSeq', 'conv', 'convSeq'), 'grind'), $.identifier)), '|')), choice($._tactic_items, dead_end($, $._tactic_items_follow))),
      seq(prec(1, seq(field('category', alias(one_token('doElem', 'doSeq'), $.identifier)), '|')), choice($._do_items, dead_end($, $._do_items_follow))),
      seq(prec(1, seq(field('category', $.identifier), '|')), repeat($._quoted))), close($, '(')),

    /* ----- operators ----- */
    _prefix_atom: $ => prec(PREC.app, seq(field('operator', $._prefix_op), field('operand', $._max_term))),
    _prefix_op: $ => choice('↑', '↓', '#', alias(choice($._coe, $._big_set_op, $._other_prefix_op), $.operator)),
    _coe: _ => one_token('↥', '⇑'),
    _big_set_op: _ => one_token('⋃₀', '⋂₀'),
    _other_prefix_op: _ => one_token('↧', '￢', '↿', '⅟'),
    _not: $ => prec.right(PREC.not, seq(field('operator', choice('¬', '!')), field('operand', operand($)))),
    unary_operation: $ => choice(
      prec.right(PREC.neg, seq(field('operator', '-'), field('operand', operand($)))),
      prec.right(PREC.prefix, seq(field('operator', choice('∂', '↾', alias($._prefix_tok, $.operator))), field('operand', operand($)))),
      prec.right(PREC.range, seq(field('operator', choice('*...', alias($._range_prefix, $.operator))), field('operand', operand($)))),
      '*...*', prec.right(PREC.arrow, seq(field('operator', $._entails), field('operand', operand($, PREC.arrow)))),
      prec.left(PREC.range, seq(field('operand', $._op_term), field('operator', $._postfix_range))),
      prec.right(PREC.pipe, seq(field('operator', choice('←', '<-')), field('operand', operand($))))),
    _prefix_tok: _ => one_token('@&', '~~~', '√'),
    _range_prefix: _ => one_token('*...<', '*...='),
    _postfix_range: $ => alias($._range_postfix, $.operator),
    _range_postfix: _ => one_token('...*', '<...*'),
    _entails: $ => $[`_bin${BINARY.findIndex(([, p]) => p === PREC.arrow)}`],
    // Also the relation of bounded quantifiers: `∀ x ≤ n, …`.
    _cmp_op: $ => choice('=', alias($._cmp_tok, $.operator), alias($._other_op, $.operator), alias($._cmp_index, $.operator)),
    _cmp_index: $ => seq(choice($._cmp_tok, $._other_op), $._op_index),
    // `→ₗ[R]`, `≃ₗ⁅R, L⁆`
    _op_index: $ => choice(seq(alias($._op_lbracket, '['), sep1($._term, choice(',', ';')), close($, '[')), seq(alias($._op_llie, '⁅'), sep1($._term, ','), close($, '⁅'))),
    _cmp_tok: _ => token(choice('=?=', '==', '!=', '<', '<=', '>', '>=', '≃', '<+', '<+:', '<:+', '<:+:', '=/=', '=~',
      re(`=[${S}]+`), re(`[≠≤≥∈∉⊆⊂⊇⊃⊑⊒≡≢~≅≈≉≍∣∤⋖⋗⊨⇒≺≼⊣≪≫⊴⊲⟂⊥∥][${S}]*[${S}]`), re('[≠≤≥∈∉⊆⊂⊇⊃⊑⊒≡≢~≅≈≉≍∣∤⋖⋗⊨⇒≺≼⊣⊴⊲⟂∥]'))),
    // Any other mathematical operator, so new notation doesn't need a grammar change.
    _other_op: _ => token(prec(-1, re(`[\\u2194-\\u21a4\\u21a6-\\u21d0\\u21d2-\\u21ff\\u2204\\u2206-\\u220d\\u2212-\\u2219\\u221d-\\u2229\\u2234-\\u22a1\\u22a3\\u22a6-\\u22bf\\u22c4-\\u22ee\\u22f0-\\u22ff\\u25a0-\\u25ff\\u27f0-\\u297f\\u29b0-\\u2aff][${S}]*`))),
    // What a trailing `fun …` or `(b : β) → γ` does doesn't depend on the precedence, so there is only one state for it.
    binary_operation: $ => choice(
      ...[['left', PREC.cmp, '_cmp_op'], ...BINARY.map(([assoc, p], i) => [assoc, p, `_bin${i}`])].flatMap(([assoc, p, op]) => {
        const head = seq(field('left', $._op_term), field('operator', $[op]));
        return [
          prec[assoc](p, seq(head, field('right', $._op_term))),
          seq(prec[assoc](p, head), field('right', $._lead_term)),
          ...(p > PREC.arrow ? [seq(prec[assoc](p, head), $._no_arrow, $._never)] : []),
        ];
      }),
    ),
    ...Object.fromEntries(BINARY.flatMap(([, , lits, toks], i) => [
      [`_bin${i}`, $ => oneOf([...lits, ...(toks.length ? [alias($[`_bin${i}_tok`], $.operator)] : []), ...(hasIndex(BINARY[i]) ? [alias($[`_bin${i}_index`], $.operator)] : [])])],
      ...(hasIndex(BINARY[i]) ? [[`_bin${i}_index`, $ => seq($[`_bin${i}_tok`], $._op_index)]] : []),
      ...(toks.length ? [[`_bin${i}_tok`, _ => token(oneOf(toks))]] : []),
    ])),
    pipe_projection: $ => prec.right(seq($._pipe_head, optional($._universes), repeat(field('argument', choice($._arg, $._lead_argument))))),
    _pipe_head: $ => prec.left(PREC.pipe, seq(field('term', $._op_term), '|>.', field('field', choice($.identifier, $.number, $._antiquotation)), repeat(seq(token.immediate('.'), field('field', choice($.identifier, $.number)))))),
    matches: $ => prec.right(PREC.cmp, seq(field('term', $._op_term), 'matches', $._match_patterns)),
    _match_patterns: $ => choice(prec.left(PREC.cmp, field('pattern', $._op_term)), prec.left(PREC.cmp + 1, seq($._match_patterns, '|', field('pattern', $._op_term)))),

    /* ----- terms with binders ----- */
    // `⇓ x => …` is a postcondition for `mvcgen`.
    fun: $ => prec.right(seq(choice('fun', 'λ', '⇓', '⇓?'), choice(
      seq($._fun_head, field('body', $._body)), $._term_alternatives))),
    _fun_head: $ => seq($._binders_start, field('binders', alias($._patterns, $.binders)), $._binders_end, optional($._type), $._darrow),
    _arrow_body: $ => seq($._darrow, field('body', $._body)),
    _darrow: _ => choice('=>', '↦'),
    _quantifier: $ => seq($._quantifier_head, field('body', $._term)),
    _quantifier_head: $ => seq($._head_start, $._binders_start, field('binders', alias($._patterns, $.binders)), $._binders_end, optional($._type),
      optional($._bound), ',', $._head_end),
    _bound: $ => choice(seq(field('relation', choice($._cmp_op, 'in', '∂')), field('bound', $._op_term), optional($._bound_condition)), $._bound_condition),
    _bound_condition: $ => seq('with', field('condition', $._op_term)),
    forall: $ => prec.right(seq(choice('∀', 'forall', 'Π'), $._quantifier)),
    exists: $ => prec.right(seq(choice('∃', 'exists'), $._quantifier)),
    sigma: $ => prec.right(seq(choice('Σ', "Σ'"), $._quantifier)),
    big_operator: $ => prec.right(seq(field('operator', alias($._big_op, $.operator)), $._quantifier)),
    _big_op: _ => token(choice(re(`[⨆⨅∑∏⋃⋂⋀⋁⨁⨂∐∫⨍∮][${S}'!*]*`), re(`[∀∃][${S}!]+`), 'Π₀')),
    // `(x : α) → β x`
    dependent_arrow: $ => prec.right(PREC.arrow, seq(repeat1(field('binder', $._bracketed_binder)), field('operator', choice('→', '->')), field('body', $._term))),
    // `(x : α) × β x`
    dependent_product: $ => prec.right(PREC.and, seq(repeat1(field('binder', $._bracketed_binder)), field('operator', choice('×', "×'")), field('body', operand($)))),

    /* ----- blocks ----- */
    // A term, on the same line or on deeper ones.
    _assigned: $ => choice(seq(':=', field('value', $._body)), dead_end($, $._assigned_follow)),
    _assigned_follow: $ => follow($, $._assigned, $._after_end, '<|>', '..'),
    _body: $ => choice(choice($._term, seq($._indent, choice($._term, $._abandoned_item), $._dedent)), dead_end($, $._body_follow)),
    _body_follow: $ => follow($, $._body, $._after_end, '<|>', '..'),
    by: $ => prec.right(seq(choice('by', 'by?'), optional($._tactic_block))),
    // `do← x` as the last argument of a function: `x` belongs to the enclosing `do` block.
    do: $ => prec.right(seq(choice('do', 'do←', 'do<-'), optional($._do_block))),
    calc: $ => prec.right(seq('calc', optional(seq($._calc_start, sep1(choice($.calc_step, $._abandoned_item), $._newline), $._dedent)))),
    calc_step: $ => prec.right(seq(field('relation', $._term), optional(seq(':=', field('proof', $._body))))),
    _tactic_block: $ => choice(seq($._block_start, choice($._tactic_items, dead_end($, $._tactic_items_follow)), $._dedent), dead_end($, $._tactic_block_follow)),
    _tactic_block_follow: $ => follow($, $._tactic_block, $._after_end, '<|>', '..'),
    _tactic_items_follow: $ => follow($, $._tactic_items, $._dedent, $._close, $._unclosed),
    _tactic_items: $ => prec.right(seq(sep1(choice($._tactic, $._abandoned_item), choice(';', $._newline)), optional(';'))),
    _do_block: $ => choice(seq($._block_start, choice($._do_items, $._do_braces, dead_end($, $._do_items_follow)), $._dedent), dead_end($, $._do_block_follow)),
    _do_braces: $ => seq(alias($._do_lbrace, '{'), $._block_start, $._do_items, $._dedent, close($, '{')),
    _do_block_follow: $ => follow($, $._do_block, $._after_end, '<|>', '..'),
    _do_items_follow: $ => follow($, $._do_items, $._dedent, $._close, $._unclosed),
    _do_items: $ => seq(sep1(choice($._do_element, $._abandoned_item), choice(';', $._newline)), optional(';')),

    _binding: $ => choice(prec.right(choice(
      seq($._name_start, choice(seq(field('name', $._binder_ident), optional(field('binders', $.binders))), field('binders', alias($._bracketed_binders, $.binders))), optional($._type)),
      seq($._pattern_start, field('pattern', $._op_term), optional($._type)))), dead_end($, $._binding_follow)),
    _bracketed_binders: $ => prec.right(repeat1($._bracketed_binder)),
    _binding_follow: $ => follow($, $._binding, $._after_end, '<|>', '..'),
    _let_head: $ => prec.right(seq(choice('let', 'letI', "let'", 'let_fun', 'let_delayed'), repeat(alias($._plus_flag, $.flag)), optional(seq('mut', repeat(alias($._plus_flag, $.flag)))), optional(choice($._binding, $._type)))),
    // Without a value, an antiquotation stands for the whole of it.
    _let: $ => prec.right(seq($._let_head, optional(choice($._assigned, seq($._value_start, $._term_alternatives))))),
    _let_rec: $ => prec.right(seq('let', alias($._rec, 'rec'), sep1(choice($.local_definition, $._antiquotation), ','))),
    _have_head: $ => prec.right(seq(choice('have', 'haveI', "have'"), repeat(alias($._plus_flag, $.flag)), optional(choice($._binding, $._type)))),
    _have: $ => prec.right(seq($._have_head, optional(choice($._assigned, seq($._value_start, $._term_alternatives))))),
    _suffices: $ => prec.right(seq('suffices', optional(prec(1, seq(field('name', choice($.identifier, $.hole, $._antiquotation)), ':'))), field('type', $._term), optional($._from))),
    _from: $ => choice(seq('from', field('value', $._body)), field('value', $.by)),
    _show: $ => choice($.show, $.calc, dead_end($, $._show_follow)),
    _show_follow: $ => follow($, $._show, $._after_end, $._after_continuation, $._after_argument, $._after_lead),
    show: $ => prec.right(seq('show', field('type', $._term), optional($._from))),
    _rest: $ => prec.right(seq(choice(alias($._let_semicolon, ';'), $._newline), field('body', $._term))),
    _term_let: $ => prec.right(seq($._let_start, choice($._let, $._let_rec, $._let_expr), $._rest)),
    _term_have: $ => prec.right(seq($._let_start, $._have, $._rest)),
    _term_suffices: $ => prec.right(seq($._let_start, $._suffices, $._rest)),
    // `assert! x; …` and `panic! x`
    _term_statement: $ => prec.right(choice(seq($._let_start, $._assertion, $._rest), $._keyword_application)),
    _statement: $ => choice($._assertion, $._keyword_application),
    _assertion: $ => choice(prec.right(seq(field('name', alias(choice('assert!', 'debug_assert!', 'dbg_trace'), $.identifier)), field('argument', $._term))), dead_end($, $._assertion_follow)),
    _assertion_follow: $ => follow($, $._assertion, $._after_end),
    _keyword_application: $ => choice(choice(
      prec.right(seq(field('name', alias($._prefix_keyword, $.identifier)), optional($._precedence), repeat($.config), optional(field('argument', $._term)))),
      prec.right(seq(field('name', alias('nomatch', $.identifier)), sep1(field('argument', $._term), ','))),
      prec.right(seq(field('name', alias(choice('throwError', 'panic!'), $.identifier)), optional(field('argument', $._term)))),
      prec.right(seq(field('name', alias('throwErrorAt', $.identifier)), $._message_start, field('argument', $._arg), field('argument', $._term))),
      seq(field('name', alias(choice('throwError', 'panic!', 'dbg_trace'), $.identifier)), choice($._message_expected, field('argument', alias($._interpolation_string, $.interpolated_string)))),
      seq(field('name', alias('throwErrorAt', $.identifier)), $._message_start, field('argument', $._arg), field('argument', alias($._interpolation_string, $.interpolated_string))),
      prec.right(seq(field('name', alias($._trace, $.identifier)), $._in_bracket, field('class', $.identifier), close($, '['),
        choice($._message_expected, field('argument', choice($._term, alias($._interpolation_string, $.interpolated_string)))))),
      prec(-1, seq(field('name', alias(choice('unsafe', 'private'), $.identifier)), field('argument', $._body)))), dead_end($, $._keyword_application_follow)),
    _keyword_application_follow: $ => follow($, $._keyword_application, $._after_end, $._after_continuation, $._after_argument, $._after_lead),
    // The string is interpolated even without a prefix. The scanner only returns this token if there is a `{` in it.
    _interpolation_string: $ => seq(alias($._interpolation_quote, '"'), repeat(choice($.escape_sequence, $.interpolation, token.immediate(prec(1, /[^"\\\{]+/)))), '"'),
    _trace: _ => token('trace['),
    _prefix_keyword: _ => one_token('mod_cast', 'leading_parser', 'trailing_parser'),
    _bit_vector: $ => prec.left(PREC.max, seq(field('left', $._max_term), field('operator', alias(token.immediate(/#'?/), $.operator)), field('right', $._term_atom))),
    _let_expr: $ => seq('let_expr', $._pattern_start, field('pattern', $._op_term), choice(':=', '←', '<-'), field('value', $._body), field('else', $.else_alternative)),
    else_alternative: $ => prec.right(seq(alias($._else_bar, '|'), field('body', $._do_block))),

    _condition: $ => choice(choice(
      seq($._if_start, optional(prec(1, seq(field('name', choice($.identifier, $.hole, $._antiquotation)), ':'))), field('condition', $._term)),
      seq($._if_let_start, 'let', field('pattern', $._term), choice(':=', '←', '<-'), field('condition', $._term))), dead_end($, $._condition_follow)),
    _condition_follow: $ => follow($, $._condition, 'then', $._loop_do, $._specification_name),
    _if_head: $ => seq(choice('if', 'bif'), $._condition, 'then'),
    _match_head: $ => seq(choice('match', 'match_expr'), $._head_start, repeat(alias($._term_config, $.config)), sep1($.discriminant, ','), 'with'),
    _alternative_patterns: $ => prec.right(repeat1(seq('|', sep1(field('pattern', $._term), ',')))),
    _alternative_head: $ => seq($._alternative_patterns, $._darrow),
    ...by_kind((kind, rule) => {
      const branch = $ => kind === 'term' ? $._body : $[rule('block')];
      return {
        if: $ => prec.right(seq($._if_head, field('then', branch($)), optional(choice(
          seq(alias($._else, 'else'), optional(field('else', branch($)))),
          seq(alias($._else_if, 'else'), field('else', alias($[rule('if')], $.if))))))),
        match: $ => prec.right(seq($._match_head, optional(choice($[rule('alternatives')], $._antiquotation)))),
        // The alternatives after a keyword. The scanner has to know that they are there if they are on one line.
        alternatives: $ => prec.right(seq($._alternatives_start, $[rule('equations')], optional($._alternatives_end))),
        equations: $ => prec.right(repeat1(alias($[rule('alternative')], $.alternative))),
        alternative: $ => prec.right(kind === 'tactic' ? seq($._alternative_patterns, optional(seq($._darrow, field('body', branch($)))))
          : seq($._alternative_head, field('body', branch($)))),
        open: $ => prec.right(seq($._open, 'in', field('body', kind === 'term' ? $._term : $[`_${kind === 'do' ? 'do_element' : 'tactic_items'}`]))),
        set_option: $ => prec.right(seq($._set_option, 'in', field('body', kind === 'term' ? $._term : $[`_${kind === 'do' ? 'do_element' : 'tactic_items'}`]))),
      };
    }),
    discriminant: $ => seq(optional(prec(1, seq(field('name', choice($.identifier, $.hole, $._antiquotation)), ':'))), field('term', $._term)),

    /* ----- elements of `do` ----- */
    _do_element: $ => choice(
      $._op_term, $._lead_common, $._do_control, $.assignment, $.break, $.continue,
      alias($._do_let, $.let), alias($._do_have, $.have), alias($._do_open, $.open), alias($._do_set_option, $.set_option), alias($._statement, $.keyword_application)),
    // These can also be on the right-hand side of a `←`.
    _do_control: $ => choice(choice(alias($._do_if, $.if), alias($._do_match, $.match), $.repeat), dead_end($, $._do_control_follow)),
    _do_control_follow: $ => follow($, $._do_control, $._newline, ';', $._dedent, $._close, $._unclosed, $._else_bar),
    _do_let: $ => prec.right(choice(
      seq($._let, optional(field('else', $.else_alternative))), $._let_rec, $._let_expr,
      seq($._let_head, choice('←', '<-'), field('value', $._do_value), optional(field('else', $.else_alternative))))),
    _do_have: $ => $._have,
    _do_value: $ => choice($._op_term, $._lead_common, $._do_control, alias($._statement, $.keyword_application), seq($._items_start, $._do_items, $._dedent)),
    assignment: $ => prec.right(seq(field('target', $._op_term), optional($._type), choice(
      $._assigned, seq(choice('←', '<-'), field('value', $._do_value))), optional(field('else', $.else_alternative)))),
    return: $ => prec.right(seq('return', optional(field('value', $._term)))),
    break: _ => 'break', continue: _ => 'continue',
    _loop_body: $ => seq(alias($._loop_do, 'do'), optional(field('body', $._do_block))),
    for: $ => prec.right(seq('for', $._loop_start, sep1($.for_range, ','), repeat($.specification), $._loop_body)),
    for_range: $ => seq(optional(prec(1, seq(field('name', $.identifier), ':'))), field('pattern', $._op_term), 'in', field('range', $._term)),
    while: $ => prec.right(seq('while', $._loop_start, $._condition, repeat($.specification), $._loop_body)),
    unless: $ => prec.right(seq('unless', $._loop_start, field('condition', $._term), $._loop_body)),
    // The contract of a declaration, or the invariant of a loop: `ensures x => x > 0`
    specification: $ => prec.right(choice(seq(field('name', alias($._given, $.identifier)), field('binders', $.binders)),
      seq(field('name', alias($._specification_name, $.identifier)), choice(field('body', $._term), seq(field('binders', $._term), optional($._type), '=>', field('body', $._term)))))),
    repeat: $ => prec.right(seq('repeat', choice(field('body', $._do_block), seq(repeat1($.specification), $._loop_body)), optional(seq('until', field('condition', $._term))))),
    try: $ => prec.right(seq('try', $._try_start, optional(field('body', $._do_block)), repeat($.catch), optional($.finally))),
    catch: $ => prec.right(seq('catch', choice(
      seq(field('name', $._binder_ident), optional($._type), $._darrow, field('body', $._do_block)), $._do_alternatives))),
    finally: $ => prec.right(seq('finally', field('body', $._do_block))),

    /* ----- tactics ----- */
    _tactic: $ => choice(
      $.tactic, $.tactic_block, $.tactic_combination, $._show, $.hole, $.synthetic_hole, $._antiquotation, $.sorry, $.obtain,
      alias($._tactic_let, $.let), alias($._tactic_have, $.have), alias($._suffices, $.suffices), alias($._tactic_if, $.if), alias($._tactic_match, $.match),
      alias($._tactic_open, $.open), alias($._tactic_set_option, $.set_option)),
    _tactic_let: $ => prec.right(choice($._let, $._let_rec,
      seq(choice('set', 'set!'), $._binding, ':=', field('value', $._body), optional(seq('with', optional('←'), field('proof', $.identifier)))))),
    _tactic_have: $ => choice($._have, prec.right(seq('replace', optional(choice($._binding, $._type)), optional($._assigned))),
      prec.right(seq('tfae_have', optional($._binding), optional(choice($._assigned, seq($._value_start, $._term_alternatives)))))),
    obtain: $ => prec.right(seq('obtain', optional($._rcases_patterns), optional($._type), optional(seq(':=', field('value', $._body), repeat(seq(',', field('value', $._term))))))),
    // `· simp`, `(simp; rfl)`, `{ simp }`
    tactic_block: $ => choice(seq(choice('·', '.'), $._tactic_block), enclosed($, '(', $._tactic_block), enclosed($, '{', $._tactic_block)),
    tactic_combination: $ => prec.left(1, seq(field('left', $._tactic), field('operator', choice('<;>', '<|>')), field('right', choice($._tactic, $.tactic_list)))),
    // `constructor <;> [simp; rfl]`
    tactic_list: $ => enclosed($, '[', $._tactic_block),
    tactic: $ => choice($._other_tactic, prec.right(seq(field('name', alias($._induction_tactic, $.identifier)), sep1($._term_argument, ','),
      repeat(choice($.using_clause, $.generalizing_clause)), optional(alias($._induction_with, $.with_clause))))),
    _other_tactic: $ => prec.right(seq(choice(
      seq(field('name', alias($._term_tactic, $.identifier)), repeat(alias($._plus_flag, $.flag)), choice(sep0($._term_argument, ','), $._argument_expected)),

      seq(field('name', alias($._block_tactic, $.identifier)), optional(choice(field('argument', $.number), $._block_number)), choice(field('body', $._tactic_block), $._tactic_choices)),
      seq(field('name', $.identifier), repeat(choice(alias($._plus_flag, $.flag), alias($._minus_flag, $.flag))), choice(repeat($._tactic_argument), $._tactic_alternatives, $._tactic_name)),
      // `guard_target =ₛ x`
      seq(field('name', $.identifier), field('operator', $._cmp_op), field('argument', $._term)),
      seq(field('name', alias(choice('case', "case'"), $.identifier)), sep1(repeat1(field('argument', $._arg)), '|')),
      seq(field('name', alias(choice('ext1', 'ext'), $.identifier)), optional($._rcases_patterns), optional(seq(':', $.number))),
      seq(field('name', alias('rintro', $.identifier)), optional($._rcases_patterns), optional($._type)),
      seq(field('name', alias($._hash_name, $.identifier)), optional($.doc_comment))),
      repeat($._clause))),
    // `cases h : x`
    _term_argument: $ => choice(prec.right(1, seq(field('argument', $._term), optional(seq(':', field('argument', $._term))), optional(seq(':=', field('argument', $._term))))), dead_end($, $._term_argument_follow)),
    _term_argument_follow: $ => follow($, $._term_argument, $._after_end, '<|>', '..'),
    _plus_flag: _ => token(/\+[a-zA-Z_][a-zA-Z_0-9'.]*/),
    _minus_flag: _ => token(/-[a-zA-Z_][a-zA-Z_0-9'.]*/),
    _tactic_argument: $ => field('argument', choice($._arg, $._lead_term, $.star, seq($.star, '-'), alias($._tactic_operation, $.binary_operation))),
    // The arguments of an unknown tactic aren't an application, so this can't be any term.
    _tactic_operation: $ => prec.left(1, seq(field('left', choice($._arg, alias($._tactic_operation, $.binary_operation))),
      field('operator', $._any_binary), field('right', $._arg))),
    _any_binary: $ => choice($._cmp_op, ...BINARY.map((_, i) => $[`_bin${i}`])),
    // `first | simp | rfl`
    _tactic_choices: $ => prec.right(seq($._alternatives_start, repeat1(alias($._tactic_choice, $.alternative)), optional($._alternatives_end))),
    _tactic_choice: $ => seq('|', field('body', $._tactic_block)),
    _clause: $ => choice($.location, $.using_clause, $.with_clause, $.generalizing_clause,
      seq('in', field('argument', $._term)), seq($._darrow, field('body', $._tactic_block))),
    location: $ => prec.right(seq('at', repeat1(choice($._arg, $.star, seq('|', '-'))))),
    using_clause: $ => prec.right(seq(choice('using', 'using!'), sep1($._term, ','))),
    generalizing_clause: $ => prec.right(seq('generalizing', repeat1($._arg))),
    // The tactic is used for all of the alternatives: `induction x with simp_all [h]`
    _induction_with: $ => prec.right(seq('with', choice($._tactic_alternatives, seq(field('body', $._tactic_block), optional($._tactic_alternatives))))),
    with_clause: $ => prec.right(seq('with', choice($._tactic_alternatives, seq($._rcases_patterns, optional(seq(':', $.number)))))),
    _rcases_patterns: $ => prec.right(repeat1($._rcases_choice)),
    _rcases_choice: $ => prec.right(choice($._rcases_pattern, $.or_pattern)),
    or_pattern: $ => prec.right(seq($._rcases_pattern, repeat1(seq(choice('|', $._pattern_bar), $._rcases_pattern)))),
    _rcases_pattern: $ => choice($.identifier, $.hole, $._antiquotation, $.clear_pattern, $.tuple_pattern, $.parenthesized_pattern, $.explicit_pattern),
    clear_pattern: _ => '-',
    tuple_pattern: $ => enclosed($, '⟨', sep0(seq($._rcases_choice, optional($._type)), ',')),
    parenthesized_pattern: $ => enclosed($, '(', $._rcases_patterns, optional($._type)),
    explicit_pattern: $ => seq('@', $._rcases_pattern),

    _after_end: $ => prec(PREC.follow, choice(...END($))),
    _after_continuation: $ => prec(PREC.follow, choice(...CONTINUATION($))),
    _after_argument: $ => prec(PREC.follow, choice(...ARGUMENT($))),
    _after_lead: $ => prec(PREC.follow, choice(...LEAD($))),

    // Two tokens, so that error recovery can't complete a rule by inserting a missing one.
    _nothing: $ => seq($._never, $._never),

    ...closing_brackets,

    /* ===== lexicals ===== */
    number: _ => token(choice(/0[xX][0-9a-fA-F](_?[0-9a-fA-F])*/, /0[oO][0-7](_?[0-7])*/, /0[bB][01](_?[01])*/, /[0-9](_?[0-9])*/)),
    float: _ => token(choice(/[0-9](_?[0-9])*\.[0-9](_?[0-9])*([eE][+-]?[0-9](_?[0-9])*)?/, /[0-9](_?[0-9])*[eE][+-]?[0-9](_?[0-9])*/)),
    char: $ => seq('\'', choice($.escape_sequence, /[^'\\\n]/), '\''),
    string: $ => seq('"', repeat(choice($.escape_sequence, token.immediate(prec(1, /[^"\\]+/)))), '"'),
    escape_sequence: _ => token.immediate(seq('\\', choice(/[\\"'rnt0{]/, /\r?\n\s*/, /x[0-9a-fA-F]{2}/, /u[0-9a-fA-F]{4}/, /u\{[0-9a-fA-F]+\}/))),
    interpolated_string: $ => seq($._interp_open, repeat(choice($.escape_sequence, $.interpolation, token.immediate(prec(1, /[^"\\\{]+/)))), '"'),
    _interp_open: _ => token(/[a-z]+!"/),

    interpolation: $ => seq(token.immediate('{'), $._in_brace, $._term, close_here($, '{')),
    name_literal: $ => seq(choice('`', '``'), choice($.identifier, $._antiquotation)),
    line_comment: _ => token(seq('--', /[^\n]*/)),
    identifier: $ => choice($._plain_ident, $._scanned_ident),
    _plain_ident: _ => /[a-zA-Z_][a-zA-Z_0-9'!?]*/,
  },
});
