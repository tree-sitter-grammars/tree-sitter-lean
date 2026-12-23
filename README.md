# tree-sitter-lean

A [tree-sitter](https://tree-sitter.github.io/) grammar for the
[Lean 4](https://lean-lang.org/) theorem prover.

The parser is designed to be a drop-in for Neovim's `nvim-treesitter`
and any other editor that consumes tree-sitter grammars. Highlight,
fold, indent, locals, and injection queries live under `queries/`.

## What this is

A **static concrete-syntax** parser for the parts of Lean 4 that
matter to editor tooling: highlighting, folding, indentation,
scope-aware features. See [below](#coverage) for its
coverage. Node names mirror Lean's own `SyntaxNodeKind`s
where doing so costs nothing — `Lean.Parser.Command.import` becomes
`import`, `Lean.Parser.Term.app` becomes `app`. Highlight captures use
the nvim-treesitter naming that maps back to Lean's
[`SemanticTokenType`][stt] vocabulary, so cold-start coloring lines up
with what the LSP server emits at runtime.

[stt]: https://github.com/leanprover/lean4/blob/master/src/Lean/Data/Lsp/LanguageFeatures.lean

## What this is *not*

A faithful reproduction of Lean's parser. Lean's parser is dynamic and
extensible: users register new tokens, notation, and categories at
runtime, and macros expand inside a `Syntax` tree the parser
materializes. Tree-sitter is LR(1) + GLR over a static grammar — it
*cannot* model any of that.

Concretely, this grammar does **not** support:

- User-defined `notation` / `syntax` / `macro` extensions. The
  `notation`, `prefix`, `infix`, `infixl`, `infixr`, `postfix`,
  `syntax`, `macro`, and `macro_rules` commands themselves parse, but
  the grammar doesn't know the syntax they introduce. An unknown
  mathematical symbol is parsed as an operator with the precedence of a
  comparison.
- The full set of Mathlib tactics. Tactics are uniformly parsed as
  generic term-shaped invocations; tooling can dispatch on the head
  identifier of an `app` node for highlighting.
- Several names in one structure field (`x y : T`) parse, but only the
  first is the field's `name`; the others end up in its `binders`.

`end` is treated as a top-level command rather than a nested closer.
Files in lean4 and Mathlib routinely leave namespaces unclosed
relative to a strict scope discipline, and a flat `end` recovers
better.

## Coverage

About 65% of the files in Mathlib and 64% of those in Lean's own `src`
directory parse without any error (December 2026). In the others, the
errors are usually confined to one declaration. What is still missing is
mostly notation that Mathlib defines, for example `K⟮X⟯`, `𝓝[≠] x` or
`E →ₗᵢ⋆[𝕜] F`, and commands defined there, such as `deprecated_module`.

Tactics are parsed like function calls, also `cases` and `induction`. A
call with further clauses (`using h`, `with x y`, `at h`, `| a | b`) is a
`tactic` node.

## Layout

Lean's blocks depend on the column of their first token. The external
scanner keeps a stack of these columns and of the open brackets, and emits
a token where a block starts, between its items, and where it ends. A
closing bracket and the end of the file also end a block.

A command keyword in column 0 ends everything that is still open, even
brackets, so that an unfinished declaration rarely affects the next one.
The keywords are listed in `is_command_word` in the scanner: add new
commands there, too.

## State-count budget

The generated `parser.c` is currently about 8 MB, with 2,600 states, and
compiles to a library of 1.6 MB. Every context of a term (in parentheses,
before `then`, in a block, …) would need its own copy of all term states,
which more than doubled the size, and made it take 50 times as long to
generate.

Therefore, the grammar accepts the same tokens after every term, and the
scanner makes sure that only the layout tokens and brackets that fit are
used. This is explained in `grammar.js` under "Follow sets". If the number
of states goes up a lot after a change, there is probably a term, an
argument, or a list of binders in a new context where fewer tokens are
valid. CI fails if there are more than 3,000 states.

The grammar also keeps the tactic and do-element vocabularies generic to
avoid more states.

## Layout

```
grammar.js               — grammar definition
src/scanner.c            — external scanner (identifiers, comments,
                           raw strings, brackets, indent tracking)
queries/
  highlights.scm         — syntax highlighting
  injections.scm         — markdown injection in doc-comments
  locals.scm             — scope-aware definition/reference tracking
  folds.scm              — block-level folds
  indents.scm            — auto-indent hints
test/corpus/             — tree-sitter test corpus
```

## Development

```sh
tree-sitter generate
tree-sitter test
```

CI checks the generated files against the output of the [nightly
tree-sitter CLI][nightly], so use that one to generate them. It is also
about ten times faster at it than version 0.27.3.

[nightly]: https://github.com/tree-sitter/tree-sitter/releases/tag/nightly

`prek` (drop-in for pre-commit) is configured via
`.pre-commit-config.yaml`.

## License

MIT — see [LICENSE](LICENSE).
