; The lines of a declaration are indented by one level, and those of its signature by two
[
  (def)
  (theorem)
  (instance)
  (example)
  (axiom)
  (opaque)
  (structure)
  (inductive)
  (local_definition)
] @indent.always

([
  (def
    type: (_) @indent)
  (theorem
    type: (_) @indent)
  (instance
    type: (_) @indent)
  (example
    type: (_) @indent)
  (axiom
    type: (_) @indent)
  (opaque
    type: (_) @indent)
  (structure
    type: (_) @indent)
  (inductive
    type: (_) @indent)
  (local_definition
    type: (_) @indent)
]
  (#set! scope "header"))

((binders) @indent
  (#has-parent? @indent
    def theorem instance example axiom opaque structure inductive local_definition)
  (#set! scope "header"))

([
  (explicit_binder)
  (implicit_binder)
  (strict_implicit_binder)
  (instance_binder)
] @indent
  (#has-parent? @indent variable)
  (#set! scope "header"))

[
  (let
    !body)
  (have
    !body)
  (show)
  (suffices
    !body)
  (obtain)
  (forall)
  (exists)
  (if)
  (for)
  (while)
  (unless)
  (repeat)
  (try)
  (catch)
  (finally)
  (return)
  (alternative)
  (assignment)
  (tactic)
  (set_builder)
  (explicit_binder)
  (implicit_binder)
  (strict_implicit_binder)
  (instance_binder)
  (attributes)
  (field_assignment)
  (field)
  (constructor)
  (macro)
  (elab)
  (macro_rules)
  (elab_rules)
  (syntax_definition)
  (notation)
  (alias)
  (simproc)
  (custom_command)
  (unification_hint)
  (initialize)
  (hash_command)
  (decreasing_by)
  (termination_by)
  (specification)
  (where_declarations)
] @indent

; in terms, the lines after a `let` are inside of it
([
  (let
    value: (_) @indent
    body: (_))
  (have
    value: (_) @indent
    body: (_))
  (suffices
    value: (_) @indent
    body: (_))
]
  (#set! scope "header"))

[
  (application)
  (parenthesized)
  (anonymous_constructor)
  (list)
  (array)
  (tactic_list)
] @indent

; (`def a := {` and `theorem a : p := calc` open only one scope)
([
  (structure_instance)
  (calc)
] @indent
  (#not-has-parent? @indent def theorem instance example local_definition))

((structure_instance) @indent
  (#lua-match? @indent "^{ *[^ \n]"))

((calc) @indent
  (#lua-match? @indent "^calc +[^ \n]"))

((fun) @indent
  (#not-has-parent? @indent def theorem instance example local_definition))

((binary_operation) @indent
  (#not-has-parent? @indent binary_operation))

; the items after `· ` are indented by one level, and so are the lines that continue the first one
(tactic_block) @indent.always

[
  (where_declarations)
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
(with_clause
  (alternative) @outdent)

; blocks end with their indentation
[
  (by)
  (do)
  (tactic_block)
  (calc)
  (where_fields)
  (where_declarations)
  (match)
  (structure_instance)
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
    (constructor))
  (def
    (alternative))
  (theorem
    (alternative))
  (instance
    (alternative))
  (local_definition
    (alternative))
] @extend

[
  (string)
  (interpolated_string)
  (raw_string)
  (block_comment)
  (doc_comment)
  (module_doc_comment)
] @opaque

; unfinished code
; (a missing term is an empty identifier)
((identifier) @extend
  (#eq? @extend ""))

; blocks without anything in them
[
  (for
    "do" .)
  (while
    "do" .)
  (unless
    "do" .)
  (if
    "else" .)
] @extend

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
  "|"
  [
    "=>"
    "↦"
  ] @indent @extend .)

; `theorem a (x : A)`
(ERROR
  [
    "def"
    "theorem"
    "lemma"
    "abbrev"
    "instance"
    "example"
  ]
  (binders) @indent.always @extend .)

(ERROR
  [
    "("
    "["
    "{"
    "⟨"
  ] @indent @extend)
