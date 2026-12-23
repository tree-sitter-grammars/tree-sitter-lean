; Highlight queries for tree-sitter-lean.
;
; Capture names follow the nvim-treesitter capture convention, which maps
; back to Lean's SemanticTokenType vocabulary (see
;   lean4/src/Lean/Data/Lsp/LanguageFeatures.lean
; for the authoritative list). When the Lean LSP server is attached, its
; semantic tokens take precedence over these queries at runtime; the
; queries provide the floor for offline/cold-start highlighting.

; ---------- comments ------------------------------------------------------

(line_comment)        @comment
(block_comment)       @comment
(doc_comment)         @comment.documentation
(module_doc_comment)  @comment.documentation

; ---------- literals ------------------------------------------------------

(num_lit)             @number
(scientific_lit)      @number.float
(char_lit)            @character
(str_lit)             @string
(raw_string)          @string.special
(interpolated_str)    @string
(escape_sequence)     @string.escape
(name_lit)            @string.special.symbol

(true_const)          @boolean
(false_const)         @boolean

((sorry) @keyword.exception)    ; Lean tags `sorry`/`admit` as leanSorryLike

; ---------- type-level constants ------------------------------------------

(type_const)          @type.builtin
(sort_const)          @type.builtin
(prop_const)          @type.builtin

; ---------- identifiers ---------------------------------------------------

; Plain identifier — default to variable. More-specific queries below
; override for declaration names, types, etc.
(identifier)          @variable

; Holes & meta-variables.
[
  (hole)
  (synth_hole)
  (cdot)
  (goal_const)
] @variable.builtin
(named_hole (identifier) @variable.builtin)
(antiquot) @variable.builtin

[
  (bot_const)
  (top_const)
  (empty_const)
] @constant.builtin

(dot_ident name: (identifier) @constructor)

; ---------- declaration names --------------------------------------------

(def           name: (identifier) @function)
(theorem       name: (identifier) @function)
(abbrev        name: (identifier) @function)
(opaque        name: (identifier) @function)
(constant      name: (identifier) @function)
(axiom         name: (identifier) @function)
(instance      name: (identifier) @function)
(alias_cmd     name: (identifier) @function)
(initialize    name: (identifier) @function)
(where_aux_def name: (identifier) @function)

(structure name: (identifier) @type)
(inductive name: (identifier) @type)

(ctor       name: (identifier) @constructor)
(ctor_alt   name: (identifier) @constructor)

(field        name: (identifier) @property)
(struct_field name: (identifier) @property)

; Namespace / section names.
(namespace name: (identifier) @module)
(section   name: (identifier) @module)
(end       name: (identifier) @module)

; Universe names.
(universe  name: (identifier) @type)

; Import paths.
(import    name: (identifier) @module)
(open      namespace: (identifier) @module)
(open      only: (identifier)      @function)
(open      scoped: (identifier)    @module)
(export    namespace: (identifier) @module)
(export    only: (identifier)      @function)

; Attribute and option names.
(attributes name: (identifier) @attribute)
(attribute_cmd name: (identifier) @attribute)
(set_option name: (identifier) @variable.member)

; Projection / field access.
(proj field: (identifier) @variable.member)
(proj field: (num_lit)    @number)

; Binders and named-argument labels.
(binders                (identifier)       @variable.parameter)
(explicit_binder        name: (identifier) @variable.parameter)
(implicit_binder        name: (identifier) @variable.parameter)
(strict_implicit_binder name: (identifier) @variable.parameter)
(instance_binder        name: (identifier) @variable.parameter)
(paren arg_name: (identifier) @variable.parameter)

; Function call: highlight the called name as @function when it's a
; bare identifier. Tactics are parsed like function calls.
(app fn: (identifier) @function.call)
(by         stmt: (identifier) @function.call)
(cdot_block stmt: (identifier) @function.call)
(tactic   tactic: (identifier) @function.call)

; Tactics that structure a proof.
(app fn: (identifier) @keyword
  (#any-of? @keyword "cases" "rcases" "induction" "case" "exact"))
(tactic tactic: (identifier) @keyword
  (#any-of? @keyword "constructor" "first" "conv" "ext"))

; ---------- keywords ------------------------------------------------------

; Module-system keywords. `module`/`prelude`/`public`/`meta`/`all` each
; have a same-named rule wrapping the literal, so we query the rules
; rather than the bare strings.
[
  (moduleTk)
  (prelude)
  (public)
  (meta)
  (all)
  "import"
] @keyword.import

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
  "initialize"
  "builtin_initialize"
  (mutual)
] @keyword

[
  "structure"
  "inductive"
  "coinductive"
  "class"
] @keyword.type

[
  "namespace"
  "section"
  "end"
  "variable"
  "omit"
  "include"
  "universe"
  "universes"
  "open"
  "hiding"
  "renaming"
  "export"
  "extends"
  "deriving"
  "where"
  "attribute"
  "set_option"
  "termination_by"
  "termination_by?"
  "structural"
  "decreasing_by"
  "in"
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
  "priority"
  "name"
  "kind"
  "behavior"
  "motive"
] @attribute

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
] @keyword.modifier

[
  "#check"
  "#check_failure"
  "#eval"
  "#print"
  "#print_axioms"
  "#reduce"
  "#synth"
  "#exit"
  "#version"
  "assert_exists"
  "assert_not_exists"
  "assert_not_imported"
  "check_assertions"
] @keyword.directive

[
  "fun"
  "λ"
] @keyword.function

[
  "let"
  "letI"
  "let_fun"
  "set"
  "obtain"
  "have"
  "have'"
  "haveI"
  "suffices"
  "show"
  "from"
  "using"
  "generalizing"
  "at"
  "by"
  "do"
  "calc"
] @keyword

[
  "if"
  "bif"
  "then"
  "else"
  "match"
  "with"
] @keyword.conditional

(for_in ["for" "in"] @keyword.repeat)

"return" @keyword.return

[
  "try"
  "catch"
  "finally"
] @keyword.exception

[
  "forall"
  "∀"
  "exists"
  "∃"
  "Σ"
  "Σ'"
  "Π"
] @keyword.operator

; ---------- operators -----------------------------------------------------

; Most operators are a named node; those that the grammar also uses for
; something else are plain tokens.
(operator) @operator

[
  "→" "->" "↔" "↦" "=>" "←" "<-"
  "||" "&&" "¬" "!" "￢" "~~~"
  "=" "::" "+" "-" "*" "%" "∂" "$" "<;>" "<|>" "|>."
  "↑" "↓" "↥" "↧" "↾" "↿" "⇑" "√" "⅟" "⋃₀" "⋂₀"
  "@" "@&" "*..." "*...="
] @operator

(star) @operator
(rest_pat) @operator

; ---------- punctuation ---------------------------------------------------

[":=" ":"] @operator
["," ";" "|" "." "//"] @punctuation.delimiter
[
  "(" ")" "{" "}" "[" "]" "⟨" "⟩" "⦃" "⦄" "{{" "}}" "#[" ".{"
  "‹" "›" "⟦" "⟧" "⟪" "⟫" "⁅" "⁆" "⌊" "⌋" "⌋₊" "⌈" "⌉" "⌉₊" "‖" "‖₊" "‖ₑ"
] @punctuation.bracket
(cdot_block "·" @punctuation.special)
(attributes ["@[" "]"] @attribute)
(interpolation ["{" "}"] @punctuation.special)
(quotation "`" @punctuation.special)
