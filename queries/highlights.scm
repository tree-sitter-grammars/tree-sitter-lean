; Identifiers
(identifier) @variable

((identifier) @variable.builtin
  (#eq? @variable.builtin "this"))

[
  (hole)
  (synth_hole)
] @character.special

(named_hole) @variable.builtin

(goal_const) @variable.builtin

; `(· + 1)`
(cdot) @variable.parameter.builtin

(antiquot) @variable.parameter

(antiquot
  kind: (identifier) @type)

; Literals
(num_lit) @number

(scientific_lit) @number.float

(char_lit) @character

[
  (str_lit)
  (raw_string)
  (interpolated_str)
] @string

(escape_sequence) @string.escape

(name_lit
  name: (identifier) @string.special.symbol) @string.special.symbol

[
  "true"
  "false"
] @boolean

[
  (bot_const)
  (top_const)
  (empty_const)
] @constant.builtin

; Types
[
  (type_const)
  (sort_const)
  (prop_const)
  "True"
  "False"
] @type.builtin

(universe
  name: (identifier) @type)

[
  (axiom
    type: (identifier) @type)
  (def
    type: (identifier) @type)
  (abbrev
    type: (identifier) @type)
  (opaque
    type: (identifier) @type)
  (instance
    type: (identifier) @type)
  (field
    type: (identifier) @type)
  (let
    type: (identifier) @type)
  (explicit_binder
    type: (identifier) @type)
  (implicit_binder
    type: (identifier) @type)
  (strict_implicit_binder
    type: (identifier) @type)
  (instance_binder
    type: (identifier) @type)
]

; Functions
; (Tactics are parsed like function calls.)
(app
  fn: (identifier) @function.call)

(by
  stmt: (identifier) @function.call)

(cdot_block
  stmt: (identifier) @function.call)

(tactic
  tactic: (identifier) @function.call)

(app
  fn: (identifier) @keyword.conditional
  (#any-of? @keyword.conditional "cases" "rcases" "induction" "by_cases"))

(match_alt
  pattern: (app
    fn: (identifier) @constructor))

(pct_macro
  name: (identifier) @function.macro
  "%" @function.macro)

; Applied types
[
  (def
    type: (app
      fn: (identifier) @type))
  (abbrev
    type: (app
      fn: (identifier) @type))
  (instance
    type: (app
      fn: (identifier) @type))
  (field
    type: (app
      fn: (identifier) @type))
  (explicit_binder
    type: (app
      fn: (identifier) @type))
  (implicit_binder
    type: (app
      fn: (identifier) @type))
  (instance_binder
    type: (app
      fn: (identifier) @type))
]

(structure
  "extends"
  (identifier) @type)

(structure
  "extends"
  (app
    fn: (identifier) @type))

; Declarations
[
  (def
    name: (identifier) @function)
  (theorem
    name: (identifier) @function)
  (abbrev
    name: (identifier) @function)
  (opaque
    name: (identifier) @function)
  (constant
    name: (identifier) @function)
  (axiom
    name: (identifier) @function)
  (instance
    name: (identifier) @function)
  (alias_cmd
    name: (identifier) @function)
  (where_aux_def
    name: (identifier) @function)
]

(initialize
  name: (identifier) @variable)

(structure
  name: (identifier) @type.definition)

(inductive
  name: (identifier) @type.definition)

[
  (ctor
    name: (identifier) @constructor)
  (ctor_alt
    name: (identifier) @constructor)
  (dot_ident
    name: (identifier) @constructor)
]

; Fields
(field
  name: (identifier) @variable.member)

(struct_field
  name: (identifier) @variable.member)

(proj
  field: (identifier) @variable.member)

; Parameters
(binders
  (identifier) @variable.parameter)

[
  (explicit_binder
    name: (identifier) @variable.parameter)
  (implicit_binder
    name: (identifier) @variable.parameter)
  (strict_implicit_binder
    name: (identifier) @variable.parameter)
  (instance_binder
    name: (identifier) @variable.parameter)
  (anon_ctor_binder
    (identifier) @variable.parameter)
  (tuple_binder
    (identifier) @variable.parameter)
  (paren
    arg_name: (identifier) @variable.parameter)
]

; Modules and namespaces
[
  (import
    name: (identifier) @module)
  (namespace
    name: (identifier) @module)
  (section
    name: (identifier) @module)
  (public_section
    name: (identifier) @module)
  (end
    name: (identifier) @module)
  (open
    namespace: (identifier) @module)
  (open
    scoped: (identifier) @module)
  (export
    namespace: (identifier) @module)
]

; Attributes and options
(attributes
  name: (identifier) @attribute)

(attribute_cmd
  name: (identifier) @attribute)

(set_option
  name: (identifier) @property)

[
  "priority"
  "name"
  "kind"
  "behavior"
  "motive"
] @property

; Keywords
[
  "attribute"
  "at"
  "by"
  "calc"
  "decreasing_by"
  "deriving"
  "end"
  "extends"
  "from"
  "generalizing"
  "have"
  "have'"
  "haveI"
  "in"
  "include"
  "initialize"
  "builtin_initialize"
  "let"
  "letI"
  "let_fun"
  "obtain"
  "omit"
  "section"
  "set"
  "show"
  "structural"
  "suffices"
  "termination_by"
  "termination_by?"
  "universe"
  "universes"
  "using"
  "variable"
  "where"
  "with"
  "do"
  (mutual)
] @keyword

[
  "infix"
  "infixl"
  "infixr"
  "prefix"
  "postfix"
  "notation"
  "notation3"
  "syntax"
  "macro"
  "macro_rules"
  "elab"
  "elab_rules"
  "declare_syntax_cat"
  "unif_hint"
  "grind_pattern"
  "register_option"
  "register_builtin_option"
  "register_error_explanation"
  "initialize_simps_projections"
  "add_decl_doc"
  "library_note"
  "recommended_spelling"
  "to_dual_insert_cast"
  "to_dual_insert_cast_fun"
] @keyword

[
  "def"
  "theorem"
  "lemma"
  "example"
  "abbrev"
  "instance"
  "axiom"
  "opaque"
  "constant"
  "alias"
  "fun"
  "λ"
] @keyword.function

[
  "structure"
  "inductive"
  "coinductive"
  "class"
  "namespace"
] @keyword.type

; (`deriving instance` and `class inductive`)
(deriving_cmd
  "instance" @keyword)

[
  "import"
  "open"
  "export"
  "hiding"
  "renaming"
  (moduleTk)
  (prelude)
  (all)
] @keyword.import

[
  "noncomputable"
  "partial"
  "nonrec"
  "private"
  "protected"
  "unsafe"
  "mut"
  "rec"
  "scoped"
  "local"
  (public)
  (meta)
] @keyword.modifier

[
  "if"
  "bif"
  "then"
  "else"
  "match"
] @keyword.conditional

(match
  "with" @keyword.conditional)

(for_in
  [
    "for"
    "in"
  ] @keyword.repeat)

"return" @keyword.return

[
  "try"
  "catch"
  "finally"
  (sorry)
] @keyword.exception

[
  "forall"
  "exists"
] @keyword.operator

; Interactive commands and checks
[
  "#check"
  "#check_failure"
  "#eval"
  "#print"
  "#print_axioms"
  "#reduce"
  "#synth"
  "#version"
  "assert_exists"
  "assert_not_exists"
  "assert_not_imported"
  "check_assertions"
] @keyword.debug

[
  "#exit"
  "set_option"
] @keyword.directive

; Operators
; (Those that are also used in other syntax are anonymous nodes.)
[
  (operator)
  (star)
  (rest_pat)
  ":="
  "←"
  "<-"
  "="
  "↔"
  "||"
  "&&"
  "¬"
  "!"
  "￢"
  "~~~"
  "+"
  "-"
  "*"
  "%"
  "∂"
  "#"
  "$"
  "<;>"
  "<|>"
  "|>."
  "∀"
  "∃"
  "Σ"
  "Σ'"
  "Π"
  "↑"
  "↓"
  "↥"
  "↧"
  "↾"
  "↿"
  "⇑"
  "√"
  "⅟"
  "⋃₀"
  "⋂₀"
  "@"
  "@&"
  "*..."
  "*...="
] @operator

(binary_op
  op: "::" @operator)

; Punctuation
[
  ","
  ";"
  "."
  ":"
  "|"
  "//"
  "→"
  "->"
  "=>"
  "↦"
] @punctuation.delimiter

(ctor
  "::" @punctuation.delimiter)

[
  "("
  ")"
  "["
  "]"
  "{"
  "}"
  "{{"
  "}}"
  "⦃"
  "⦄"
  "⟨"
  "⟩"
  "@["
  "#["
  ".{"
  "‹"
  "›"
  "⟦"
  "⟧"
  "⟪"
  "⟫"
  "⁅"
  "⁆"
  "⌊"
  "⌋"
  "⌋₊"
  "⌈"
  "⌉"
  "⌉₊"
  "‖"
  "‖₊"
  "‖ₑ"
] @punctuation.bracket

(cdot_block
  "·" @punctuation.special)

(interpolation
  [
    "{"
    "}"
  ] @punctuation.special)

(quotation
  "`" @punctuation.special)

; Comments
[
  (line_comment)
  (block_comment)
] @comment @spell

[
  (doc_comment)
  (module_doc_comment)
] @comment.documentation @spell
