; Scopes
[
  (module)
  (def)
  (theorem)
  (example)
  (abbrev)
  (instance)
  (axiom)
  (opaque)
  (constant)
  (structure)
  (inductive)
  (where_aux_def)
  (fun)
  (forall)
  (exists)
  (match_alt)
  (by)
  (do_block)
  (cdot_block)
] @local.scope

; Definitions
([
  (def
    name: (identifier) @local.definition.function)
  (theorem
    name: (identifier) @local.definition.function)
  (abbrev
    name: (identifier) @local.definition.function)
  (opaque
    name: (identifier) @local.definition.function)
  (constant
    name: (identifier) @local.definition.function)
  (axiom
    name: (identifier) @local.definition.function)
  (instance
    name: (identifier) @local.definition.function)
  (where_aux_def
    name: (identifier) @local.definition.function)
]
  (#set! definition.function.scope "parent"))

([
  (structure
    name: (identifier) @local.definition.type)
  (inductive
    name: (identifier) @local.definition.type)
]
  (#set! definition.type.scope "parent"))

[
  (ctor
    name: (identifier) @local.definition.function)
  (ctor_alt
    name: (identifier) @local.definition.function)
]

(field
  name: (identifier) @local.definition.field)

(namespace
  name: (identifier) @local.definition.namespace)

(import
  name: (identifier) @local.definition.import)

(let
  name: (identifier) @local.definition.var)

(have
  name: (identifier) @local.definition.var)

[
  (binders
    (identifier) @local.definition.parameter)
  (explicit_binder
    name: (identifier) @local.definition.parameter)
  (implicit_binder
    name: (identifier) @local.definition.parameter)
  (strict_implicit_binder
    name: (identifier) @local.definition.parameter)
  (instance_binder
    name: (identifier) @local.definition.parameter)
  (anon_ctor_binder
    (identifier) @local.definition.parameter)
  (tuple_binder
    (identifier) @local.definition.parameter)
]

; References
(identifier) @local.reference
