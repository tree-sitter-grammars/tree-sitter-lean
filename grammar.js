/** Prototype: slim + layout-aware Lean grammar (experiment, not for merge as is) */
/// <reference types="tree-sitter-cli/dsl" />
// Precedences as declared in Init/Prelude.lean, Init/Notation.lean and Mathlib.
const PREC = {
  pipe: 1, alt: 18, iff: 20, arrow: 25, or: 30, and: 35, not: 40, cmp: 50, bind: 55, seq: 60, add: 65,
  cons: 67, sup: 68, inf: 69, mul: 70, smul: 73, neg: 75, pow: 80, comp: 90, prefix: 100, app: 110, proj: 120,
};
const sep1 = (rule, sep) => seq(rule, repeat(seq(sep, rule)));
const sep0 = (rule, sep) => optional(sep1(rule, sep));

// Sub-/superscripts that Mathlib appends to operators: →ₗ ≃ₜ =ᶠ ∘ₗ ⊗ₘ …
const S = '\\u00b2\\u00b3\\u00b9\\u2070-\\u209f\\u1d2c-\\u1d6a\\u1d78\\u1d9b-\\u1dbf\\u02b0-\\u02b8\\u02e0-\\u02e4\\u2c7c\\u2c7d';
const re = s => new RegExp(s);

// [associativity, precedence, operators needed as literals elsewhere, operator-only token]
const BINARY = [
  ['right', PREC.pipe, ['$'], ['<|']],
  ['left', PREC.pipe, ['<;>'], ['|>']],
  ['right', PREC.alt, ['<|>'], []],
  ['right', PREC.iff, ['↔'], ['<->', '⇔']],
  ['right', PREC.arrow, ['→', '->'], [re(`→[${S}+*o⋆]+`), re(`[⟶↪↠⥤≌⟹⇨⇀⟷⊸⟿↝][${S}+*o]*`), re(`≃[${S}+*o]+`)]],
  ['right', PREC.or, [], ['∨', '\\/', '<||>', re(`[⊕⊻][${S}']*`)]],
  ['left', PREC.or, ['||'], []],
  ['right', PREC.and, [], ['∧', '/\\', '<&&>', '⊼', re(`×[${S}']*`)]],
  ['left', PREC.and, ['&&'], []],
  ['right', PREC.bind, [], ['>>=', '=<<', '>=>', '<=<']],
  ['left', PREC.seq, [], ['>>', '<<', '<*>', '*>', '<*', '|||', '^^^', '&&&', '^^', '...', '...=', '<...', '<...=']],
  ['left', PREC.add, ['+', '-', '↾'], ['++', '∪', re(`[+][${S}]+`), re(`-[${S}]+`), re(`[∆⊞△⇂][${S}]*`)]],
  ['right', PREC.cons, ['::'], [re(`::[${S}]+`)]],
  ['left', PREC.sup, [], ['⊔']],
  ['left', PREC.inf, [], ['⊓']],
  ['left', PREC.mul, ['*', '%', '∂'], ['/', '\\', '∩', '↓∩', '＼', '／', re(`[*/%][${S}]+`), re(`[⊗∗⋆⬝⊛⊠⊙◫⨯⧸∙⨳⋊⋉≀⊚◁▷⊡∔⊟⊘⊖⋄⊎][${S}']*`)]],
  ['right', PREC.smul, [], [re(`[•▸][${S}]*`)]],
  ['right', PREC.pow, [], [re(`\\^[${S}]*`), '<<<', '>>>']],
  ['right', PREC.comp, [], [re(`''[${S}]*`), re(`⁻¹'[${S}]*`), re(`[∘≫⋙≪][${S}≫']*`), '<$>', '<&>']],
];

const oneOf = rules => rules.length === 1 ? rules[0] : choice(...rules);

export default grammar({
  name: 'lean',

  externals: $ => [
    $._scanned_ident, $.block_comment, $.doc_comment, $.module_doc_comment, $.raw_string,
    $._indent,       // a deeper line starts a block
    $._dedent,       // ends either kind of block
    $._newline,      // next item of the enclosing block
    $._norm_open,
    $._block_start,  // a block whose column is that of the next token, on this line or a later one
    $._fields_start, // like `_block_start`, after `{`/`with` if a `field := value` follows
    $._brace_start,  // after any other `{`
    $._command_start,    // before a command keyword in column 0, even where the grammar doesn't allow it
    $._command_expected, // never emitted: tells the scanner that a command can follow anyway
    $.error_sentinel,
  ],
  extras: $ => [/[ \t\r\n]/, $.line_comment, $.block_comment, $.doc_comment, $.module_doc_comment],
  word: $ => $._plain_ident,
  conflicts: $ => [
    [$.import, $.public_section, $._decl_prefix],
    [$.public_section, $._decl_prefix],
    [$.struct_field, $._term_atom],
    [$._term_atom, $._binder_ident],

  ],

  rules: {
    module: $ => seq(optional($.moduleTk), optional($.prelude), repeat($.import), repeat(seq(optional($._command_start), $._command))),
    moduleTk: _ => 'module',
    prelude: _ => 'prelude',
    import: $ => seq(optional($.public), optional($.meta), 'import', optional($.all), field('name', $.identifier)),
    public: _ => 'public', meta: _ => 'meta', all: _ => 'all',

    /* ===== commands ===== */
    _command: $ => choice(
      $.check, $.eval, $.print, $.reduce, $.namespace, $.section, $.public_section, $.end, $.variable, $.universe,
      $.open, $.export, $.set_option, $.deriving_cmd, $.assert_cmd, $.decl_doc_cmd, $.grind_pattern_cmd,
      $.register_cmd, $.unif_hint_cmd, $.declare_syntax_cat_cmd, $.mutual, $.declaration, $._modifiable_cmd,
    ),
    // Commands that can also carry attributes and modifiers.
    _modifiable_cmd: $ => choice(
      $.alias_cmd, $.initialize, $.attribute_cmd, $.notation_decl_cmd, $.syntax_cmd, $.macro_cmd, $.macro_rules_cmd, $.elab_rules_cmd,
    ),
    mutual: _ => 'mutual',
    declare_syntax_cat_cmd: $ => seq('declare_syntax_cat', field('name', $.identifier),
      optional(seq('(', 'behavior', ':=', field('behavior', $.identifier), ')'))),
    register_cmd: $ => prec.right(seq(
      choice('register_builtin_option', 'register_option', 'register_error_explanation'),
      field('name', $.identifier), optional($._type_spec),
      optional(choice(seq(':=', field('value', $._term)), $.struct_lit)))),
    unif_hint_cmd: $ => prec.right(seq('unif_hint', optional(field('name', $.identifier)), repeat($._bracketed_binder),
      'where', sep0($._term, choice(',', ';')))),
    assert_cmd: $ => prec.right(seq(
      choice('assert_not_exists', 'assert_not_imported', 'assert_exists', 'check_assertions', '#exit', '#version'),
      repeat(field('target', $.identifier)))),
    decl_doc_cmd: $ => prec.right(seq(
      choice('add_decl_doc', 'library_note', 'recommended_spelling', 'initialize_simps_projections', 'to_dual_insert_cast', 'to_dual_insert_cast_fun'),
      field('name', choice($.identifier, $.str_lit)), repeat(field('arg', $.paren)),
      repeat(seq(field('clause', choice('=>', 'for', 'in', ':=')), field('rhs', $._term))))),
    grind_pattern_cmd: $ => seq('grind_pattern', field('name', $.identifier), '=>', sep1(field('pattern', $._term), ',')),
    alias_cmd: $ => seq('alias', field('name', choice($.identifier, $.anon_ctor)), ':=', field('value', $._term)),

    _prec_ann: $ => seq(token.immediate(':'), field('prec', choice($.num_lit, $.identifier))),
    notation_decl_cmd: $ => seq(
      choice('infix', 'infixl', 'infixr', 'prefix', 'postfix', 'notation', 'notation3'),
      optional($._prec_ann), repeat($._named_attr), repeat1(field('op', $._syntax_item)), '=>', field('target', $._term)),
    macro_rules_cmd: $ => prec.right(seq('macro_rules', optional($._prec_ann), repeat($._named_attr), $._match_alts)),
    elab_rules_cmd: $ => prec.right(seq('elab_rules', repeat($._named_attr), optional(seq(':', field('category', $.identifier))), $._match_alts)),
    macro_cmd: $ => seq(choice('macro', 'elab'), optional($._prec_ann), repeat($._named_attr), repeat($._syntax_item),
      ':', field('category', $.identifier), optional(seq('<=', $.identifier)), '=>', field('body', $._body)),
    syntax_cmd: $ => prec.right(seq('syntax', optional($._prec_ann), repeat($._named_attr), choice(
      seq(field('name', $.identifier), ':=', repeat1($._syntax_item)),
      seq(repeat1($._syntax_item), ':', field('category', $.identifier))))),
    // The `syntax` DSL has its own small vocabulary; it doesn't need terms.
    _syntax_item: $ => choice($._syntax_atom, $.syntax_postfix, $.syntax_alt),
    _syntax_atom: $ => choice($.str_lit, $.nonreserved_atom, $.identifier, $.prec_annotated, $.syntax_group),
    syntax_group: $ => prec.right(seq(choice('(', seq(field('name', $.identifier), token.immediate('('))), sep1(repeat1($._syntax_item), choice(',', '=>')), ')')),
    syntax_postfix: $ => prec.left(seq(field('inner', $._syntax_atom),
      field('op', choice(...['*', '?', '+', ',*', ',+', ',*,?', ',+,?'].map(x => token.immediate(x)))))),
    syntax_alt: $ => prec.right(seq(field('lhs', choice($._syntax_atom, $.syntax_postfix)), '<|>', field('rhs', $._syntax_item))),
    nonreserved_atom: $ => seq('&', field('lit', $.str_lit)),

    deriving_cmd: $ => seq('deriving', optional('noncomputable'), 'instance', sep1(field('class', $.identifier), ','), 'for', sep1(field('target', $.identifier), ',')),
    _in_cmd: $ => seq('in', field('body', $._command)),
    set_option: $ => prec.right(seq('set_option', field('name', $.identifier),
      field('value', choice($.identifier, $.num_lit, $.str_lit, $.true_const, $.false_const)), optional($._in_cmd))),
    attribute_cmd: $ => prec.right(seq('attribute', '[', sep1($._attr_instance, ','), ']', repeat1(field('target', $.identifier)), optional($._in_cmd))),
    initialize: $ => prec.right(seq(choice('initialize', 'builtin_initialize'),
      optional(seq(field('name', $._binder_ident), choice($._assign_op, seq($._type_spec, choice(':=', '←'))))), $._body)),
    public_section: $ => prec.right(seq(optional($.attributes), $.public, optional($.meta), optional($.decl_modifiers), 'section', optional(field('name', $.identifier)))),
    check: $ => seq(choice('#check', '#check_failure', '#synth'), field('term', $._term)),
    eval: $ => seq('#eval', field('term', $._body)),
    print: $ => seq(choice('#print', '#print_axioms'), field('term', $._term)),
    reduce: $ => seq('#reduce', field('term', $._term)),
    namespace: $ => seq(optional($.decl_modifiers), 'namespace', field('name', $.identifier)),
    section: $ => prec.right(seq(optional($.attributes), optional($.decl_modifiers), 'section', optional(field('name', $.identifier)))),
    end: $ => prec.right(seq('end', optional(field('name', $.identifier)))),
    variable: $ => prec.right(seq(choice('variable', 'omit', 'include'), repeat1(choice($._bracketed_binder, $.identifier)), optional($._in_cmd))),
    universe: $ => prec.right(seq(choice('universe', 'universes'), repeat1(field('name', $.identifier)))),
    open: $ => prec.right(seq('open', $._open_decl, optional($._in_cmd))),
    _open_decl: $ => prec.right(choice(
      seq(field('namespace', $.identifier), '(', repeat1(field('only', $.identifier)), ')'),
      seq('scoped', repeat1(field('scoped', $.identifier))),
      seq(repeat1(field('namespace', $.identifier)), optional(choice(
        seq('hiding', repeat1(field('hiding', $.identifier))),
        seq('renaming', sep1(seq($.identifier, choice('→', '->'), $.identifier), ','))))))),
    export: $ => seq('export', field('namespace', $.identifier), '(', repeat1(field('only', $.identifier)), ')'),

    /* ----- declarations ----- */
    declaration: $ => choice($._decl, seq($._decl_prefix, choice($._decl, $._modifiable_cmd))),
    _decl: $ => choice($._command_expected, $.def, $.theorem, $.example, $.abbrev, $.instance, $.axiom, $.opaque, $.constant, $.structure, $.inductive),
    _decl_prefix: $ => choice(
      seq($.attributes, optional($._visibility_mods), optional($.decl_modifiers)),
      seq($._visibility_mods, optional($.decl_modifiers)),
      $.decl_modifiers),
    _visibility_mods: $ => repeat1(choice($.public, $.meta)),
    decl_modifiers: $ => repeat1(choice('noncomputable', 'partial', 'nonrec', 'private', 'protected', 'unsafe', 'local',
      prec.right(seq('scoped', optional(seq('[', field('namespace', $.identifier), ']')))))),
    attributes: $ => seq('@[', sep1($._attr_instance, ','), ']'),
    _attr_instance: $ => seq(optional(choice('scoped', 'local')), $._attribute),
    _attribute: $ => seq(field('name', choice($.identifier, alias(seq('-', $.identifier), $.unary_op))), repeat(field('arg', choice(
      $._term_atom, alias($._attr_unary, $.unary_op), '+', '%', '=', prec(-1, '←'), '→', '↔', prec(-1, '.'))))),
    _attr_unary: $ => prec.right(1, seq(field('op', choice('-', '←')), field('rhs', $._term_atom))),

    _universe_list: $ => seq(token.immediate('.{'), sep1(field('level', $._term), ','), '}'),
    _decl_head: $ => prec.right(seq(field('name', $.identifier), optional($._universe_list), optional($._binders))),
    _sig: $ => prec.right(seq($._decl_head, optional($._type_spec))),
    def: $ => prec.right(seq('def', $._sig, $._decl_val, optional($._deriving_clause))),
    abbrev: $ => prec.right(seq('abbrev', $._sig, $._decl_val, optional($._deriving_clause))),
    theorem: $ => prec.right(seq(choice('theorem', 'lemma'), $._sig, $._decl_val)),
    example: $ => prec.right(seq('example', optional($._binders), optional($._type_spec), $._decl_val)),
    _named_attr: $ => seq('(', field('attr', choice('priority', 'name', 'kind')), ':=', field('value', $._term), ')'),
    instance: $ => prec.right(seq('instance', repeat($._named_attr), choice($._sig, seq(repeat($._bracketed_binder), $._type_spec)), $._decl_val)),
    axiom: $ => seq('axiom', $._decl_head, $._type_spec),
    opaque: $ => prec.right(seq('opaque', $._sig, optional($._decl_val))),
    constant: $ => prec.right(seq('constant', $._sig, optional($._decl_val))),
    _parents: $ => prec.right(choice($._type_spec, seq(optional($._type_spec), $._extends_clause))),
    structure: $ => prec.right(seq(choice('structure', 'class'), $._decl_head, optional($._parents), optional($._structure_body), optional($._deriving_clause))),
    _structure_body: $ => prec.right(seq('where', optional(choice(
      $.field,
      seq($._indent, choice(
        seq($.ctor, repeat(seq(optional($._newline), $.field))),
        sep1($.field, $._newline)), optional($._deriving_clause), $._dedent))))),
    _inductive_kw: _ => choice('inductive', 'coinductive', seq('class', 'inductive')),
    _inductive_body: $ => prec.right(choice(seq(choice('where', ':='), repeat($.ctor_alt)), repeat1($.ctor_alt))),
    inductive: $ => prec.right(seq($._inductive_kw, $._decl_head, optional($._parents), optional($._inductive_body), optional($._deriving_clause))),
    _extends_clause: $ => seq('extends', sep1(seq($._term, optional($._type_spec)), ',')),
    ctor: $ => seq(optional($.decl_modifiers), field('name', $.identifier), '::'),
    _field_sig: $ => prec.right(seq(field('name', $._binder_ident), optional($._binders), optional($._type_spec),
      optional(field('default', seq(':=', $._body))))),
    field: $ => choice(seq(optional($.attributes), optional($.decl_modifiers), $._field_sig),
      seq('(', $._field_sig, ')'), seq('[', $._field_sig, ']'), seq('{', $._field_sig, '}')),
    ctor_alt: $ => prec.right(seq('|', optional($.attributes), optional($.decl_modifiers), field('name', $.identifier), optional($._binders), optional($._type_spec))),
    _deriving_clause: $ => prec.right(seq('deriving', sep1($.identifier, ','))),

    _decl_val: $ => prec.right(seq(
      choice(seq(':=', field('body', $._body)), $._match_alts, $.where_struct),
      optional($.where_decls), repeat(choice($.termination_by, $.decreasing_by)))),
    termination_by: $ => prec.right(seq(choice('termination_by', 'termination_by?'), optional('structural'), sep0($._term, ','), optional(seq('=>', $._term)))),
    decreasing_by: $ => seq('decreasing_by', $._block_body),
    _type_spec: $ => field('type', seq(':', $._term)),
    where_struct: $ => prec.right(seq('where', optional(choice('...', alias($._where_field, $.struct_field),
      seq($._indent, sep1(alias($._where_field, $.struct_field), $._newline), $._dedent))))),
    _where_field: $ => prec.right(seq(optional($.attributes), field('name', $.identifier), optional($._binders), optional($._type_spec),
      optional(choice(seq(':=', field('value', $._body)), $._match_alts)))),
    where_decls: $ => seq('where', choice($.where_aux_def, seq($._indent, sep1($.where_aux_def, $._newline), $._dedent))),
    where_aux_def: $ => prec.right(seq(optional($.attributes), optional($.decl_modifiers), $._sig,
      choice(seq(':=', field('body', $._body)), $._match_alts),
      repeat(choice($.termination_by, $.decreasing_by)))),

    /* ===== binders ===== */
    _binders: $ => prec.right(alias(repeat1($._binder), $.binders)),
    _binder: $ => choice($._pattern_ident, $._bracketed_binder),
    _pattern_ident: $ => choice($._binder_ident, $.tuple_binder, $.anon_ctor_binder, $.dot_ident),
    tuple_binder: $ => seq('(', $._pattern_ident, ',', sep1($._pattern_ident, ','), ')'),
    anon_ctor_binder: $ => seq('⟨', sep0(seq($._pattern_ident, optional($._type_spec)), ','), '⟩'),
    _binder_ident: $ => choice($.identifier, $.hole),
    _bracketed_binder: $ => choice($.explicit_binder, $.implicit_binder, $.strict_implicit_binder, $.instance_binder),
    explicit_binder: $ => seq('(', choice(repeat1(field('name', $._binder_ident)), field('name', $.anon_ctor_binder)),
      optional($._type_spec), optional(field('default', seq(':=', $._term))), ')'),
    implicit_binder: $ => seq('{', repeat1(field('name', $._binder_ident)), optional($._type_spec), optional(seq(':=', $._term)), '}'),
    strict_implicit_binder: $ => seq(choice('⦃', '{{'), repeat1(field('name', $._binder_ident)), optional($._type_spec),
      choice('⦄', alias($._strict_implicit_close, '}}'))),
    _strict_implicit_close: _ => seq('}', token.immediate('}')),
    instance_binder: $ => seq('[', optional(seq(field('name', $.identifier), ':')), field('type', $._term), ']'),

    /* ===== terms ===== */
    _term: $ => choice($._lead_term, $._op_term),
    _lead_term: $ => choice($.fun, $.let, $.have, $.suffices, $.show, $.if_then_else, $.forall, $.exists, $.sigma, $.big_op_binder,
      $.by, $.do_block, $.for_in, $.try, $.return, $.match, $.calc, alias($._explicit_lead, $.explicit_mode)),
    _op_term: $ => choice($._term_atom, $.app, $.proj, $.subscript, $.postfix_op, $.binary_op, $.unary_op, $.universe_app),
    _term_atom: $ => choice(
      $.identifier, $.num_lit, $.scientific_lit, $.char_lit, $.str_lit, $.raw_string, $.interpolated_str, $.name_lit, $.hole,
      $.synth_hole, $.named_hole, $.cdot, $.dot_ident, $.type_const, $.sort_const, $.prop_const, $.true_const, $.false_const,
      $.bot_const, $.top_const, $.empty_const, $.goal_const, $.sorry, $.paren, $.anon_ctor, $.anon_subterm, $.quotient_lit,
      $.floor_lit, $.ceil_lit, $.norm_lit, $.lie_lit, $.dbl_angle_lit, $.list_lit, $.range_lit, $.array_lit, $.struct_lit, $.set_builder,
      $.subtype_lit, $.brace_binder, $.rest_pat, $.prec_annotated, $.pct_macro, $.antiquot, $.explicit_mode, $.quotation,
      alias($._prefix_atom, $.unary_op), alias(choice('λ_', '∞'), $.identifier)),

    dot_ident: $ => seq('.', field('name', $.identifier)),
    rest_pat: _ => '..',
    prec_annotated: $ => seq(field('name', $.identifier), token.immediate(':'), field('prec', choice($.identifier, $.num_lit))),
    pct_macro: $ => seq(field('name', $.identifier), token.immediate('%')),
    antiquot: $ => prec.right(seq(
      choice($._antiquot_ident, seq($._antiquot_open, $._term, ')'), seq($._antiquot_obrack, $._term, ']')),
      optional(seq(token.immediate(':'), field('kind', $.identifier))),
      optional(field('repeat', $._antiquot_repeat)))),
    _antiquot_repeat: _ => choice(...['?', '*', '+', ',*', ',+', ',?', ';*'].map(x => token.immediate(x))),
    _antiquot_ident: _ => token(seq('$', /[A-Za-z_α-ωΑ-Ω][A-Za-z_α-ωΑ-Ω0-9₀-₉']*/)),
    _antiquot_open: _ => token(seq('$', '(')),
    _antiquot_obrack: _ => token(seq('$', '[')),
    explicit_mode: $ => prec(PREC.prefix, seq('@', field('term', choice($.identifier, $.dot_ident, $.paren)))),
    _explicit_lead: $ => prec(PREC.prefix, seq('@', field('term', choice($.fun, $.match)))),
    hole: _ => '_', synth_hole: _ => '?_', named_hole: $ => seq('?', $.identifier), cdot: _ => '·',
    type_const: $ => prec.right(1, seq('Type', optional(choice($.identifier, '*')))),
    sort_const: $ => prec.right(1, seq('Sort', optional(choice($.identifier, '*')))),
    prop_const: _ => 'Prop', bot_const: _ => '⊥', top_const: _ => '⊤', empty_const: _ => '∅', goal_const: _ => '⊢',
    true_const: _ => choice('True', 'true'), false_const: _ => choice('False', 'false'), sorry: _ => choice('sorry', 'admit'),

    paren: $ => seq('(', optional(choice(
      seq(field('arg_name', $.identifier), ':=', field('arg_value', $._term), repeat(seq(',', $._term))),
      field('section', choice('↑', '↓', '↥', '⇑')),
      seq($._pat_term, optional(choice($._type_spec, ':')), repeat(seq(choice(',', ';'), $._pat_term))))), ')'),
    // `h | h'` alternatives of rcases patterns.
    _pat_term: $ => choice($._term, $.clear_pat, $.or_pat),
    clear_pat: _ => '-',
    or_pat: $ => seq(choice($._term, $.clear_pat), repeat1(seq('|', choice($._term, $.clear_pat)))),
    anon_ctor: $ => seq('⟨', sep0(seq($._pat_term, optional($._type_spec)), ','), '⟩'),
    anon_subterm: $ => seq('‹', $._term, '›'),
    quotient_lit: $ => seq('⟦', $._term, '⟧'),
    floor_lit: $ => seq('⌊', $._term, choice('⌋', '⌋₊')),
    ceil_lit: $ => seq('⌈', $._term, choice('⌉', '⌉₊')),
    norm_lit: $ => seq($._norm_open, $._term, choice('‖', '‖₊', '‖ₑ')),
    lie_lit: $ => seq('⁅', sep1($._term, ','), '⁆'),
    dbl_angle_lit: $ => seq('⟪', sep0($._term, ','), '⟫'),
    list_lit: $ => seq('[', sep0(choice($._pat_term, $.star), ','), optional(','), ']'),
    star: _ => '*',
    range_lit: $ => seq('[', optional(field('start', $._term)), ':', optional(field('stop', $._term)), optional(seq(':', field('step', $._term))), ']'),
    _array_open: _ => token(/#[a-z]*\[/),
    array_lit: $ => seq(alias($._array_open, '#['), sep0($._term, ','), optional(','), ']'),

    struct_lit: $ => seq('{', choice(
      seq($._brace_start, optional(choice(
        seq(field('source', $._comma_terms), 'with', $._field_list),
        $._punned_fields,
        field('elem', $._comma_terms)))),
      seq($._field_block, optional($._type_spec))), '}'),
    _comma_terms: $ => seq(sep1($._term, ','), optional(',')),
    _field_list: $ => choice($._field_block, seq($._brace_start, optional($._punned_fields))),
    _punned_fields: $ => sep1($.struct_field, ','),
    _field_block: $ => seq($._fields_start, sep1($.struct_field, choice(',', $._newline, seq(',', $._newline))), optional(','), $._dedent),
    _set_binder: $ => seq('{', $._brace_start, field('binder', $._op_term)),
    set_builder: $ => seq($._set_binder, optional($._type_spec), '|', field('pred', $._term), '}'),
    subtype_lit: $ => seq($._set_binder, optional($._type_spec), '//', field('pred', $._term), '}'),
    // `{α : Type u} → …`
    brace_binder: $ => seq($._set_binder, $._type_spec, '}'),
    struct_field: $ => choice(
      seq(field('name', $.identifier), optional($._binders), ':=', field('value', $._body)),
      $.rest_pat,
      prec.dynamic(-1, field('name', $.identifier))),

    app: $ => prec.left(PREC.app, seq(field('fn', $._op_term), field('arg', choice($._term_atom, $._lead_term, alias($._not, $.unary_op))))),
    proj: $ => prec.left(PREC.proj, seq(field('term', $._op_term), token.immediate('.'), field('field', choice($.identifier, $.num_lit)))),
    universe_app: $ => prec.left(PREC.proj, seq(field('term', $._op_term), $._universe_list)),
    postfix_op: $ => prec.left(PREC.proj, seq(field('term', $._op_term), field('op', alias($._postfix_tok, $.operator)))),
    _postfix_tok: _ => token(choice(re(`[\\u00b2\\u00b3\\u00b9\\u2070-\\u207f\\u1d2c-\\u1d61\\u1d9b-\\u1dbf\\u02b0-\\u02b8]+`), re('[†✝ᗮ♯♭ˣ₊✶]'), '⟧\'')),
    subscript: $ => prec.left(PREC.proj, seq(field('term', $._op_term), token.immediate('['),
      sep1(field('index', $._term), choice(',', ';', ':')), ']',
      optional(choice(token.immediate('?'), token.immediate('!'), seq(token.immediate("'"), field('proof', $._term_atom)))))),

    /* ----- operators ----- */
    _prefix_atom: $ => prec(PREC.prefix, seq(field('op', $._prefix_op), field('rhs', $._term_atom))),
    _prefix_op: _ => choice('↥', '↑', '↓', '⇑', '√', '⋃₀', '⋂₀', '#', '￢', '~~~', '@&', '↿', '⅟', '*...', '*...='),
    _not: $ => prec(PREC.not, seq(field('op', choice('¬', '!')), field('rhs', choice($._op_term, $._lead_term)))),
    unary_op: $ => choice(
      prec(PREC.not, seq(field('op', choice('¬', '!')), field('rhs', choice($._op_term, $._lead_term)))),
      prec(PREC.neg, seq(field('op', '-'), field('rhs', choice($._op_term, $._lead_term)))),
      prec(PREC.prefix, seq(field('op', choice('∂', '↾', '↧')), field('rhs', choice($._op_term, $._lead_term)))),
      prec.right(PREC.pipe, seq(field('op', choice('←', '<-')), field('rhs', choice($._op_term, $._lead_term))))),
    // Also the relation of bounded quantifiers: `∀ x ≤ n, …`.
    _cmp_op: $ => choice('=', alias($._cmp_tok, $.operator), alias($._other_op, $.operator)),
    _cmp_tok: _ => token(choice('==', '!=', '<', '<=', '>', '>=', '≃',
      re(`=[${S}]+`), re(`[≠≤≥∈∉⊆⊂⊇⊃⊑⊒≡≢~≅≈≉≍∣∤⋖⋗⊨⇒≺≼⊣≪≫⊴⊲⟂⊥∥][${S}]*[${S}]`), re('[≠≤≥∈∉⊆⊂⊇⊃⊑⊒≡≢~≅≈≉≍∣∤⋖⋗⊨⇒≺≼⊣⊴⊲⟂∥]'))),
    // Any other mathematical operator, so new notation doesn't need a grammar change.
    _other_op: _ => token(prec(-1, re(`[\\u2194-\\u21a4\\u21a6-\\u21d0\\u21d2-\\u21ff\\u2204\\u2206-\\u220d\\u2212-\\u2219\\u221d-\\u2229\\u2234-\\u22a1\\u22a3\\u22a6-\\u22bf\\u22c4-\\u22ff\\u25a0-\\u25ff\\u27f0-\\u297f\\u29b0-\\u2aff][${S}]*`))),
    binary_op: $ => choice(
      prec.left(PREC.cmp, seq(field('lhs', $._op_term), field('op', $._cmp_op), field('rhs', choice($._op_term, $._lead_term)))),
      ...BINARY.map(([assoc, p], i) => prec[assoc](p, seq(field('lhs', $._op_term), field('op', $[`_bin${i}`]), field('rhs', choice($._op_term, $._lead_term))))),
      prec.left(PREC.pipe, seq(field('lhs', $._op_term), field('op', '|>.'), field('rhs', $.identifier), repeat(field('arg', $._term_atom)))),
    ),
    ...Object.fromEntries(BINARY.flatMap(([, , lits, toks], i) => [
      [`_bin${i}`, $ => oneOf([...lits, ...(toks.length ? [alias($[`_bin${i}_tok`], $.operator)] : [])])],
      ...(toks.length ? [[`_bin${i}_tok`, _ => token(oneOf(toks))]] : []),
    ])),

    /* ----- binder-using terms ----- */
    fun: $ => prec.right(seq($._fun_kw, choice(
      seq($._binders, optional($._type_spec), $._darrow, field('body', $._body)), $._match_alts))),
    _fun_kw: _ => choice('fun', 'λ'),
    _darrow: _ => choice('=>', '↦'),
    _quant_head: $ => seq($._binders, optional(choice($._type_spec,
      seq(field('rel', choice($._cmp_op, 'in', '∂')), field('bound', $._op_term), optional(seq('with', $._op_term))))), ','),
    forall: $ => prec.right(seq($._forall_kw, $._quant_head, field('body', $._term))),
    _forall_kw: _ => choice('∀', 'forall', 'Π'),
    exists: $ => prec.right(seq($._exists_kw, $._quant_head, field('body', $._term))),
    _exists_kw: _ => choice('∃', 'exists'),
    sigma: $ => prec.right(seq($._sigma_kw, $._quant_head, field('body', $._term))),
    _sigma_kw: _ => choice('Σ', "Σ'"),
    big_op_binder: $ => prec.right(seq(alias($._big_op, $.operator), $._quant_head, field('body', $._term))),
    _big_op: _ => token(choice(re(`[⨆⨅∑∏⋃⋂⋀⋁⨁⨂∐∫⨍∮][${S}'!*]*`), re(`[∀∃][${S}!]+`), 'Π₀')),

    /* ----- blocks -----
     * `_body` is a term, or several items on their own deeper lines; `_block_body` always opens a block at the next token. */
    _body: $ => choice($._term, seq($._indent, $._items, $._dedent)),
    _block_body: $ => seq($._block_start, $._items, $._dedent),
    _items: $ => seq(sep1(field('stmt', $._stmt), choice(';', $._newline)), optional(';')),
    _stmt: $ => choice($._term, $.block_assign, $.cdot_block, $.tactic, $.catch, $.finally),
    // `x := v`, `x : T ← v` and the steps of `calc`.
    block_assign: $ => prec.right(seq(field('name', choice($._term, $.tactic)), choice(':=', '←'), field('value', $._body), optional($._else_alt))),
    cdot_block: $ => seq('·', $._block_body),
    // A tactic call with keyword clauses: `simpa [a] using h`, `rcases h with ⟨x, y⟩ | z`, `first | a | b`, `ext x : 1`, `conv => …`.
    tactic: $ => prec.right(seq(field('tactic', $._term), repeat1($._clause))),
    _clause: $ => prec.right(choice(
      seq('using', $._term), seq('generalizing', repeat1($._term_atom)), seq('with', choice($._with_pats, $._match_alts)),
      seq(':', $._term), seq(',', $._term), $._alternatives, seq(choice('<;>', '<|>'), $._term), seq('at', repeat1(choice($._term_atom, $.star))), $.catch, seq($._darrow, field('body', $._body)))),

    _with_pats: $ => prec.right(seq($._pat_atom, repeat(seq(optional('|'), $._pat_atom)))),
    _pat_atom: $ => choice($._term_atom, $.clear_pat),
    _alternatives: $ => prec.right(repeat1(seq('|', field('alt', $._body)))),
    // An empty block is valid, and what there is while typing.
    by: $ => prec.right(seq('by', optional($._block_body))),
    do_block: $ => prec.right(seq('do', optional($._block_body))),
    // The `do` block is parsed as the last argument of the range, as for `while c do`: telling them apart needs GLR.
    for_in: $ => prec.right(seq('for', sep1($._for_range, ','))),
    _for_range: $ => seq(optional(seq(field('hyp', $.identifier), ':')), field('name', $._pattern_ident), 'in', field('range', $._term)),
    // `catch` and `finally` are siblings of `try` in the block, like `end` for `namespace`: attaching them more than doubles generate time.
    try: $ => prec.right(seq('try', optional($._block_body))),
    catch: $ => prec.right(seq('catch', choice(seq($._catch_head, field('handler', $._body)), $._match_alts))),
    _catch_head: $ => seq(field('name', $._pattern_ident), $._darrow),
    finally: $ => prec.right(seq('finally', optional($._block_body))),
    return: $ => prec.right(seq('return', optional($._term))),
    calc: $ => prec.right(seq('calc', optional($._block_body))),

    _assign_op: _ => choice(':=', '←', '<-'),
    _let_kw: _ => choice('let', 'letI', 'set', 'let_fun'),
    _let_head: $ => prec.right(seq($._let_kw, optional(choice('mut', seq('rec', optional($.attributes)))),
      optional(choice(
        seq(field('name', $._pattern_ident), optional($._binders)),
        field('name', choice($.struct_lit, $.quotation, $.array_lit, $.list_lit)))))),
    _let_typed: $ => seq($._let_head, $._type_spec),
    _named_head: $ => prec.right(choice($._type_spec, seq(field('name', $._pattern_ident), optional($._binders), optional($._type_spec)))),
    // `let some x := e | return`: what to do if the pattern doesn't match.
    _else_alt: $ => prec.right(seq('|', field('else', $._body))),
    let: $ => prec.right(choice($._let_alts, seq($._let_bind, field('value', $._body), optional($._let_tail)))),
    _let_alts: $ => prec.right(seq(choice($._let_head, $._let_typed), $._match_alts)),
    _let_bind: $ => choice(seq($._let_head, $._assign_op), seq($._let_typed, choice(':=', '←')), seq($._obtain_head, ':=')),
    _obtain_head: $ => prec.right(seq('obtain', sep1(choice($._term_atom, $.clear_pat), '|'), optional($._type_spec))),
    _let_tail: $ => prec.right(choice($._else_alt, seq('with', $.identifier), $._cont)),
    _cont: $ => prec.right(seq(';', field('body', $._term))),
    _have_head: $ => prec.right(seq(choice('have', 'haveI', "have'"), optional(choice($._named_head,
      seq(alias(repeat1($._bracketed_binder), $.binders), $._type_spec))))),
    have: $ => prec.right(seq($._have_head, optional($._have_val), optional($._cont))),
    _have_val: $ => prec.right(choice(seq(':=', field('value', $._body)), $._match_alts)),
    suffices: $ => prec.right(seq('suffices', $._suffices_goal, optional($._from))),
    _suffices_goal: $ => prec.right(choice(seq(field('name', $._binder_ident), $._type_spec), field('type', $._term))),
    _from: $ => prec.right(choice(seq('from', field('value', $._body)), prec(1, $.by))),
    show: $ => prec.right(seq('show', field('type', $._term), optional($._from))),

    _if_head: $ => seq(choice('if', 'bif'), optional(choice(seq(field('hyp', $._binder_ident), ':'), $._if_let)), field('cond', $._term), 'then'),
    _if_let: $ => prec(1, seq('let', field('pattern', $._term), choice(':=', '←'))),
    if_then_else: $ => prec.right(seq($._if_head, field('then', $._body), optional(seq('else', field('else', $._body))))),
    match: $ => prec.right(seq($._match_head, $._match_alts)),
    _match_head: $ => seq('match', repeat($._match_opt), sep1($._scrutinee, ','), 'with'),
    _scrutinee: $ => seq(optional(seq(field('hyp', $._binder_ident), ':')), field('scrutinee', $._term)),
    _match_opt: $ => seq('(', choice('generalizing', 'motive'), ':=', $._term, ')'),
    _match_alts: $ => prec.right(repeat1($.match_alt)),
    match_alt: $ => prec.right(seq($._patterns, field('body', $._body))),
    _patterns: $ => seq(repeat1(seq('|', sep1(field('pattern', $._term), ','))), $._darrow),

    /* ===== lexicals ===== */
    num_lit: _ => token(choice(/0[xX][0-9a-fA-F](_?[0-9a-fA-F])*/, /0[oO][0-7](_?[0-7])*/, /0[bB][01](_?[01])*/, /[0-9](_?[0-9])*/)),
    scientific_lit: _ => token(choice(/[0-9](_?[0-9])*\.[0-9]?(_?[0-9])*([eE][+-]?[0-9](_?[0-9])*)?/, /[0-9](_?[0-9])*[eE][+-]?[0-9](_?[0-9])*/)),
    char_lit: $ => seq('\'', choice($.escape_sequence, /[^'\\\n]/), '\''),
    str_lit: $ => seq('"', repeat(choice($.escape_sequence, token.immediate(prec(1, /[^"\\]+/)))), '"'),
    escape_sequence: _ => token.immediate(seq('\\', choice(/[\\"'rnt0{]/, /\r?\n\s*/, /x[0-9a-fA-F]{2}/, /u[0-9a-fA-F]{4}/, /u\{[0-9a-fA-F]+\}/))),
    interpolated_str: $ => seq($._interp_open, repeat(choice($.escape_sequence, $.interpolation, token.immediate(prec(1, /[^"\\\{]+/)))), '"'),
    _interp_open: _ => token(/[a-z]+!"/),
    interpolation: $ => seq(token.immediate('{'), $._term, '}'),
    name_lit: $ => seq(choice('`', '``'), field('name', $.identifier)),
    quotation: $ => seq('`', token.immediate('('), optional(prec.dynamic(1, seq(field('category', $.identifier), '|'))), sep1($._term, ';'), ')'),
    line_comment: _ => token(seq('--', /[^\n]*/)),
    identifier: $ => choice($._plain_ident, $._scanned_ident),
    _plain_ident: _ => /[a-zA-Z_][a-zA-Z_0-9'!?]*/,
  },
});
