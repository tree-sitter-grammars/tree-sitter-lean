; The lines of a declaration are indented by one level, and those of its signature by two
[
  (def)
  (theorem)
  (abbrev)
  (instance)
  (example)
  (axiom)
  (opaque)
  (constant)
  (structure)
  (inductive)
  (where_aux_def)
] @indent.always

([
  (def
    type: (_) @indent)
  (theorem
    type: (_) @indent)
  (abbrev
    type: (_) @indent)
  (instance
    type: (_) @indent)
  (example
    type: (_) @indent)
  (axiom
    type: (_) @indent)
  (opaque
    type: (_) @indent)
  (constant
    type: (_) @indent)
  (structure
    type: (_) @indent)
  (inductive
    type: (_) @indent)
  (where_aux_def
    type: (_) @indent)
]
  (#set! scope "header"))

([
  (binders)
  (explicit_binder)
  (implicit_binder)
  (strict_implicit_binder)
  (instance_binder)
] @indent
  (#has-parent? @indent
    def theorem abbrev instance example axiom opaque constant structure inductive where_aux_def
    variable)
  (#set! scope "header"))

[
  (let)
  (have)
  (show)
  (suffices)
  (forall)
  (exists)
  (if_then_else)
  (for_in)
  (try)
  (catch)
  (finally)
  (return)
  (match_alt)
  (block_assign)
  (tactic)
  (set_builder)
  (explicit_binder)
  (implicit_binder)
  (strict_implicit_binder)
  (instance_binder)
  (attributes)
  (struct_field)
  (field)
  (ctor_alt)
  (macro_cmd)
  (macro_rules_cmd)
  (elab_rules_cmd)
  (syntax_cmd)
  (notation_decl_cmd)
  (alias_cmd)
  (register_cmd)
  (unif_hint_cmd)
  (initialize)
  (eval)
  (check)
  (decreasing_by)
  (termination_by)
  (where_decls)
] @indent

[
  (app)
  (paren)
  (anon_ctor)
  (list_lit)
  (array_lit)
] @indent

; (`def a := {` and `theorem a : p := calc` open only one scope)
([
  (struct_lit)
  (calc)
] @indent
  (#not-has-parent? @indent def theorem abbrev instance example where_aux_def))

((struct_lit) @indent
  (#lua-match? @indent "^{ *[^ \n]"))

((calc) @indent
  (#lua-match? @indent "^calc +[^ \n]"))

((fun) @indent
  (#not-has-parent? @indent def theorem abbrev instance example where_aux_def))

((binary_op) @indent
  (#not-has-parent? @indent binary_op))

; the items after `· ` are indented by one level, and so are the lines that continue the first one
(cdot_block) @indent.always

[
  (where_decls)
  (termination_by)
  (decreasing_by)
  "else"
  "}"
  "]"
  ")"
  "⟩"
] @outdent

[
  (def
    "deriving" @outdent)
  (structure
    "deriving" @outdent)
  (inductive
    "deriving" @outdent)
]

; the alternatives of `cases x with` are not indented
(tactic
  (match_alt) @outdent)

; blocks end with their indentation
[
  (by)
  (do_block)
  (cdot_block)
  (calc)
  (where_struct)
  (where_decls)
  (match)
  (struct_lit)
  (try)
  (catch)
  (finally)
] @extend

[
  (structure
    "where")
  (inductive
    "where")
  (inductive
    (ctor_alt))
  (def
    (match_alt))
  (abbrev
    (match_alt))
  (theorem
    (match_alt))
  (instance
    (match_alt))
  (where_aux_def
    (match_alt))
] @extend

[
  (str_lit)
  (interpolated_str)
  (raw_string)
  (block_comment)
  (doc_comment)
  (module_doc_comment)
] @opaque

; unfinished code
; (a missing term is an empty identifier)
((identifier) @extend
  (#eq? @extend ""))

; `theorem a (x : A)`
((where_struct
  (MISSING "where")) @indent
  (#set! scope "header"))

(ERROR
  [
    "def"
    "theorem"
    "lemma"
    "abbrev"
    "instance"
    "example"
  ]) @indent @extend

(ERROR
  [
    ":="
    "←"
    "=>"
    "↦"
    "then"
    "else"
    "from"
    "by"
    "do"
    "calc"
    "try"
    "finally"
    "where"
    ","
  ] .) @indent @extend

(ERROR
  ":" .) @indent.always @extend

(ERROR
  "|" @indent @extend
  [
    "=>"
    "↦"
  ] .)

(ERROR
  [
    "("
    "["
    "{"
    "⟨"
  ] @indent @extend)
