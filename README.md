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
coverage. Nodes are named after what they are (`application`,
`binary_operation`, `structure_instance`, …), and their parts are
fields. Highlight captures use the nvim-treesitter names.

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
- Tactics by name. All of them, also those of Mathlib, are parsed as a
  `tactic` with a `name` and arguments; tooling can use the `name` for
  highlighting.

`end` is treated as a top-level command rather than a nested closer.
Files in lean4 and Mathlib routinely leave namespaces unclosed
relative to a strict scope discipline, and a flat `end` recovers
better.

## Coverage

The goal is to parse Lean itself completely. Notation that is defined in
libraries comes second.

| Files | without any error |
| --- | --- |
| Lean's own `src` directory | 98% |
| Lean's tests | 92% |
| Mathlib | 79% |

(December 2026. Lean's tests include some that are not valid.) In the
others, the errors are usually confined to one declaration. For 97% of the
files in `src`, the tree also agrees with that of Lean's own parser about
what belongs together.

Of Lean's syntax, a few rare forms are missing, like binders of a structure's
constructor (`where mk (p) ::`). Of Mathlib's, it is mostly notation with
brackets or bars of its own, for example `K⟮X⟯`, `|x|`, `𝓝[≠] x`, or
`{f n | n : ℕ}`.

Tactics with a term as their argument (`exact`, `rw`, …), with a block
(`all_goals`, `case`, …), or with alternatives (`cases`, `induction`, …)
are known to the scanner, see `is_term_tactic` there. Any other name takes
arguments like a function. Clauses (`at h`, `using h`, `with x y`,
`generalizing x`) are nodes of their own.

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

The generated `parser.c` is currently about 13 MB, with 4,500 states, and
compiles to a library of 2.7 MB. Every context of a term (in parentheses,
before `then`, in a block, …) would need its own copy of all term states,
which more than doubled the size, and made it take 50 times as long to
generate.

Therefore, the grammar accepts the same tokens after every term, and the
scanner makes sure that only the layout tokens and brackets that fit are
used. This is explained in `grammar.js` under "Follow sets". If the number
of states goes up a lot after a change, there is probably a term, an
argument, or a list of binders in a new context where fewer tokens are
valid. CI fails if there are more than 5,000 states.

States with more than 64 valid symbols have a full row in the parse table,
which is most of the size. Every token and every rule is a column of it.
That's why tokens that are valid in the same places are a single one where
the tree doesn't have to tell them apart (`one_token`), and why small rules
are inlined.

The grammar also keeps the vocabulary of tactics generic to avoid more
states.

## Files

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

The generated `parser.c` is large and changes completely with every update,
so it is not in the repository, only in the release archives. Run
`tree-sitter generate` before building the parser or one of the bindings
from a checkout; `tree-sitter generate src/grammar.json` does the same
without a JavaScript runtime.

`grammar.json` and `node-types.json` are in the repository. CI checks them
against the output of the latest release of the tree-sitter CLI.

`prek` (drop-in for pre-commit) is configured via
`.pre-commit-config.yaml`.

## License

MIT — see [LICENSE](LICENSE).
