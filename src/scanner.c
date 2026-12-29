/*
 * External scanner for tree-sitter-lean.
 *
 * Tokens:
 *   1. `_scanned_ident`: dotted, `«quoted»`, or Unicode identifiers. Plain
 *      ASCII identifiers with a single component go through tree-sitter's
 *      internal lexer so that keyword extraction works.
 *   2. Nested block, doc, and module doc comments.
 *   3. Raw strings with matching numbers of `#`.
 *   4. Brackets. The scanner has to know which ones are open, since the
 *      grammar accepts any closing bracket after a term, see "Follow sets" in
 *      `grammar.js`.
 *   5. Layout tokens that delimit blocks and their items, and
 *      `_command_start` before each command. A command keyword in column 0
 *      ends everything that is still open, which limits the effect of an
 *      error to one command.
 *   6. Tokens for what the parser can't finish: `_unclosed`, `_abandoned_item`,
 *      and `_abandoned_command`.
 *
 * Lean's character classifications mirror `src/Init/Meta/Defs.lean`
 * upstream.
 */

#include "tree_sitter/parser.h"
#include "tree_sitter/alloc.h"
#include "tree_sitter/array.h"

#include <stdbool.h>
#include <stdint.h>
#include <string.h>

/* In the order of `externals` in the grammar. */
enum TokenType {
  SCANNED_IDENT, BLOCK_COMMENT, DOC_COMMENT, MODULE_DOC_COMMENT, RAW_STRING_LITERAL, NAME_ANTIQUOT,
  LPAREN, LBRACKET, LBRACE, LBRACES, LSTRICT, LANGLE, LGUILLEMET, LQUOTIENT,
  LFLOOR, LCEIL, LLIE, LINNER, LCORNER, LNORM,
  IMMEDIATE_LPAREN, IMMEDIATE_LBRACKET,
  TRIPLE_OPEN, NEG_SUCC_OPEN, NEG_SUCC_CLOSE, QUOTED_LPAREN, BINDER_LPAREN, BINDER_LBRACKET, BINDER_LBRACE, CONFIG_LPAREN,
  TACTIC_LPAREN, FIELDS_LBRACE, UPDATE_LBRACE,
  CLOSE,
  INDENT, ITEMS_START, DEDENT, NEWLINE, BLOCK_START, CALC_START, FIELDS_START, COMMAND_START, END_OF_FILE,
  IN_PAREN, IN_BRACKET, IN_BRACE, HEAD_START, HEAD_END, IF_START, IF_LET_START, TRY_START, LOOP_START, LET_SEMICOLON, LET_START, SIGNATURE_START, VALUE_START,
  ALTERNATIVES_START, ALTERNATIVES_END, REC, NAME_START, PATTERN_START, NO_ARROW, BINDERS_START, BINDERS_END, MORE_BINDERS, ANTIQUOT_KIND, OP_LBRACKET, OP_LLIE, DO_LBRACE, INACCESSIBLE_OPEN, TERM_EXPECTED, ARGUMENT_EXPECTED, BLOCK_NUMBER, TACTIC_NAME, MESSAGE_EXPECTED, MESSAGE_START, PATTERN_BAR, COMMAND_EXPECTED,
  ELSE, ELSE_IF, LOOP_DO, GIVEN, SPECIFICATION_NAME, ELSE_BAR, DOT, INTERPOLATION_QUOTE, PERCENT, TERM_TACTIC, INDUCTION_TACTIC, BLOCK_TACTIC,
  UNCLOSED, MISSING_CLOSE, ABANDONED_ITEM, ABANDONED_COMMAND, NEVER, ERROR_SENTINEL,
};

#define NORM_BAR        0x2016 // ‖
#define SUBSCRIPT_PLUS  0x208a // ₊

#define ID_BEGIN_ESCAPE 0x00ab // «
#define ID_END_ESCAPE   0x00bb // »

static inline bool is_alpha_ascii(int32_t c) {
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z');
}

static inline bool is_digit_ascii(int32_t c) {
  return c >= '0' && c <= '9';
}

static bool is_letter_like(int32_t c) {
  return (0x3b1   <= c && c <= 0x3c9   && c != 0x3bb)
      || (0x391   <= c && c <= 0x3a9   && c != 0x3a0 && c != 0x3a3)
      || (0x3ca   <= c && c <= 0x3fb)
      || (0x1f00  <= c && c <= 0x1ffe)
      || (0x2100  <= c && c <= 0x214f)
      || (0x1d400 <= c && c <= 0x1d7ff)  /* Math alphanumeric symbols (𝟙, 𝒜, 𝔽, …) */
      || (0x00c0  <= c && c <= 0x00ff && c != 0x00d7 && c != 0x00f7)
      || (0x0100  <= c && c <= 0x017f);
}

static bool is_subscript_alnum(int32_t c) {
  return (0x2080 <= c && c <= 0x2089)
      || (0x2090 <= c && c <= 0x209c)
      || (0x1d62 <= c && c <= 0x1d6a)
      || c == 0x2c7c;
}

static bool is_id_first(int32_t c) {
  return is_alpha_ascii(c) || c == '_' || is_letter_like(c);
}

static bool is_id_rest(int32_t c) {
  return is_alpha_ascii(c)
      || is_digit_ascii(c)
      || c == '_' || c == '\'' || c == '!' || c == '?'
      || is_letter_like(c) || is_subscript_alnum(c);
}

struct Scanner {
  /* The open blocks and brackets, see below. The first entry is the block of the whole file. */
  Array(uint16_t) open;
  /* The value of `line_end` at the last NEWLINE, so that this item isn't abandoned before it has begun. */
  uint16_t item;
  /* The column after the last block comment if that began in column 0, or 0: a command can follow on the same line. */
  uint16_t comment;
};
#define RETRIED UINT16_MAX /* in `item`, see `scan_recovery` */
#define NO_RECOVERY (UINT16_MAX - 1) /* in `item`: inside a string or a quotation, where a line break does not mean anything */

static inline void advance(TSLexer *lexer) { lexer->advance(lexer, false); }
static inline void skip(TSLexer *lexer)    { lexer->advance(lexer, true); }

/* ---------- identifier --------------------------------------------------- */

/* Consume a component of an identifier: `«…»` or `isIdFirst isIdRest*`. */
static bool scan_ident_part(TSLexer *lexer) {
  if (lexer->lookahead == ID_BEGIN_ESCAPE) {
    advance(lexer);
    while (lexer->lookahead != ID_END_ESCAPE) {
      if (lexer->eof(lexer) || lexer->lookahead == '\n') return false;
      advance(lexer);
    }
    advance(lexer);
    return true;
  }
  if (!is_id_first(lexer->lookahead)) return false;
  do advance(lexer); while (is_id_rest(lexer->lookahead));
  return true;
}

/* Consume the components after the first one. `unusual` is explained below. */
static bool scan_ident_parts(TSLexer *lexer, bool unusual) {
  lexer->mark_end(lexer);
  while (lexer->lookahead == '.') {
    advance(lexer);
    if (!scan_ident_part(lexer)) break;
    unusual = true;
    lexer->mark_end(lexer);
  }
  if (!unusual) return false;
  lexer->result_symbol = SCANNED_IDENT;
  return true;
}

/*
 * Continue an identifier after its first character. `unusual` is whether that
 * was something other than a plain ASCII identifier with a single component
 * allows. If this isn't the case for the rest either, return false, so that
 * tree-sitter's internal lexer handles the token, which might be a keyword.
 */
static bool scan_identifier_continue(TSLexer *lexer, bool unusual) {
  while (is_id_rest(lexer->lookahead)) {
    unusual |= lexer->lookahead >= 0x80;
    advance(lexer);
  }
  return scan_ident_parts(lexer, unusual);
}

static bool scan_identifier(TSLexer *lexer) {
  if (lexer->lookahead == ID_BEGIN_ESCAPE) return scan_ident_part(lexer) && scan_ident_parts(lexer, true);
  if (!is_id_first(lexer->lookahead)) return false;
  bool unusual = lexer->lookahead >= 0x80;
  advance(lexer);
  return scan_identifier_continue(lexer, unusual);
}

/* ---------- comments ----------------------------------------------------- */

/*
 * Consume the body of a `/- … -/` style comment, honoring nesting.
 * The opening `/-` (or `/--`, `/-!`) must already have been consumed.
 */
static bool scan_block_comment_body(TSLexer *lexer) {
  unsigned depth = 1;
  while (depth > 0) {
    if (lexer->eof(lexer)) return false;
    if (lexer->lookahead == '/') {
      advance(lexer);
      if (lexer->lookahead == '-') {
        advance(lexer);
        depth++;
      }
    } else if (lexer->lookahead == '-') {
      advance(lexer);
      if (lexer->lookahead == '/') {
        advance(lexer);
        depth--;
      }
    } else {
      advance(lexer);
    }
  }
  return true;
}

/* Read a comment after its `/-`; the next character tells which kind it is. */
static bool scan_comment(struct Scanner *scanner, TSLexer *lexer, const bool *valid_symbols) {
  int kind;
  const uint32_t column = lexer->get_column(lexer);
  const bool in_column_0 = column == 2 || (scanner->comment && column == scanner->comment + 3u); /* `/- … -/ /- … -/` */
  if (lexer->lookahead == '-' && valid_symbols[DOC_COMMENT]) {
    advance(lexer);
    kind = DOC_COMMENT;
  } else if (lexer->lookahead == '!' && valid_symbols[MODULE_DOC_COMMENT]) {
    advance(lexer);
    kind = MODULE_DOC_COMMENT;
  } else if (valid_symbols[BLOCK_COMMENT]) {
    kind = BLOCK_COMMENT;
  } else {
    return false;
  }

  if (!scan_block_comment_body(lexer)) return false;
  lexer->mark_end(lexer); /* the layout scan has already called it */
  scanner->comment = in_column_0 ? (uint16_t)lexer->get_column(lexer) : 0;
  lexer->result_symbol = kind;
  return true;
}

/*
 * A comment at the start of a line doesn't tell what the line is, since it can
 * be followed by something that goes on with the last item, like `else`. So if
 * it is alone on its line, read it before any layout tokens.
 */
static bool scan_comment_line(TSLexer *lexer) {
  advance(lexer);
  if (lexer->lookahead != '-') return false;
  advance(lexer);
  if (lexer->lookahead == '-' || lexer->lookahead == '!' || !scan_block_comment_body(lexer)) return false;
  if (lexer->lookahead != '\n' && lexer->lookahead != '\r') return false;
  lexer->mark_end(lexer);
  lexer->result_symbol = BLOCK_COMMENT;
  return true;
}

/* ---------- raw strings -------------------------------------------------- */

/*
 * Recognize r"…", r#"…"#, r##"…"##, … with matching `#` counts. The
 * leading `r` is assumed already consumed by the dispatcher.
 */
static bool skip_raw_string(TSLexer *lexer) {
  unsigned hashes = 0;
  while (lexer->lookahead == '#') {
    advance(lexer);
    hashes++;
  }
  if (lexer->lookahead != '"') return false;
  advance(lexer);

  for (;;) {
    if (lexer->eof(lexer)) return false;
    if (lexer->lookahead == '"') {
      advance(lexer);
      unsigned seen = 0;
      while (seen < hashes && lexer->lookahead == '#') {
        advance(lexer);
        seen++;
      }
      if (seen == hashes) return true;
    } else {
      advance(lexer);
    }
  }
}

static bool scan_raw_string_after_r(TSLexer *lexer) {
  if (!skip_raw_string(lexer)) return false;
  lexer->mark_end(lexer);
  lexer->result_symbol = RAW_STRING_LITERAL;
  return true;
}

/* Read an identifier component, as far as it fits. Returns whether it is plain ASCII. */
static bool scan_long_word(TSLexer *lexer, char word[32], uint32_t *length) {
  uint32_t n = 0;
  bool ascii = true;
  while (is_id_rest(lexer->lookahead)) {
    if (n < 31) word[n] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
    ascii &= lexer->lookahead < 0x80;
    n++;
    advance(lexer);
  }
  word[n < 31 ? n : 31] = 0;
  *length = n;
  return ascii;
}

static bool scan_word(TSLexer *lexer, char word[32]) {
  uint32_t length;
  return scan_long_word(lexer, word, &length);
}

/* ---------- commands ----------------------------------------------------- */

static bool is_one_of(const char *w, const char *const *words) {
  for (; *words; words++) if (!strcmp(w, *words)) return true;
  return false;
}

/* (There is no `strchr` in Wasm parsers.) */
static bool has_underscore(const char *w) { return memchr(w, '_', strlen(w)); }

static bool is_fixpoint_word(const char *w) {
  static const char *const words[] = {"partial_fixpoint", "coinductive_fixpoint", "inductive_fixpoint", NULL};
  return is_one_of(w, words);
}

static bool is_command_word(const char *w) {
  static const char *const words[] = {
    "abbrev", "alias", "attribute", "axiom", "builtin_dsimproc", "builtin_initialize", "builtin_simproc", "class", "coinductive",
    "configuration", "constant", "def", "dsimproc", "elab", "elab_rules", "end", "example", "export", "include", "inductive",
    "infix", "infixl", "infixr", "initialize", "instance", "lemma", "library_note", "local", "macro", "macro_rules",
    "meta", "mutual", "namespace", "noncomputable", "nonrec", "notation", "notation3", "omit", "opaque", "open",
    "partial", "postfix", "prefix", "private", "protected", "public", "run_cmd", "scoped", "seal", "section", "set_option",
    "simproc", "structure", "syntax", "theorem", "unif_hint", "universe", "universes", "unsafe", "unseal", "variable",
    "grind_pattern", "declare_syntax_cat", "add_decl_doc", NULL};
  return is_one_of(w, words);
}

/* Tactics whose arguments are whole terms, separated by commas, or a name and a term, like in `cases h : x` */
static bool is_term_tactic(const char *w) {
  static const char *const words[] = {
    "absurd", "apply", "apply_fun", "apply_mod_cast", "by_cases", "by_cases!", "by_contra", "by_contra!", "cases", "cases'",
    "change", "congrm", "contrapose", "contrapose!", "convert", "convert!", "convert_to", "eapply", "exact", "exact_mod_cast", "exacts",
    "exists", "existsi", "fapply", "guard_expr", "guard_hyp", "fun_cases", "fun_induction", "generalize", "induction", "induction'", "injection", "interval_cases",
    "linear_combination", "linear_combination2", "nomatch", "pattern", "rcases", "refine", "refine'", "refine_lift", "refine_lift'", "rename",
    "rsuffices", "specialize", "trans", "transitivity", "use", "use!", "wlog", "wlog!", NULL};
  return is_one_of(w, words);
}

/* Those that can have several arguments, separated by commas */
static bool is_list_tactic(const char *w) {
  static const char *const words[] = {
    "exacts", "exists", "existsi", "generalize", "induction", "nomatch", "use", "use!", NULL};
  return is_one_of(w, words);
}

/* Those with an argument like `h : x` */
static bool is_name_tactic(const char *w) {
  static const char *const words[] = {
    "by_cases", "by_cases!", "by_contra", "by_contra!", "cases", "cases'", "fun_cases", "fun_induction", "guard_hyp", "induction'", "rcases", "wlog", "wlog!", NULL};
  return is_one_of(w, words);
}

/* Tactics whose argument is a sequence of tactics */
static bool is_block_tactic(const char *w) {
  static const char *const words[] = {
    "all_goals", "any_goals", "classical", "fail_if_success", "first", "focus", "iterate", "repeat", "repeat'", "repeat1", "repeat1'",
    "decreasing_with", "show_term", "solve", "stop", "success_if_fail", "try", "unhygienic", "with_implicit", "with_reducible",
    "with_reducible_and_instances", "with_unfolding_all", "with_unfolding_none", NULL};
  return is_one_of(w, words);
}

/* ---------- open blocks and brackets ------------------------------------- */

/*
 * An entry is a block, with the column of its items, or a bracket. The grammar
 * accepts the same tokens after every term, so only the scanner knows what can
 * end or separate something.
 */
#define COMMA_FLAG     0x8000 /* a list of fields, which a `,` doesn't end */
#define BRACKET_FLAG   0x4000 /* a bracket; the lower bits are its kind */
#define ABANDONED_FLAG 0x2000 /* a block whose current item has been abandoned */
#define INLINE_FLAG    0x1000 /* a block that starts after something else on its line */
#define CALC_FLAG      0x0800 /* the first step of a `calc` that starts on the same line */
#define TERM_FLAG      0x0400 /* a term on a line of its own, so a `:=` that isn't in a `let` ends it */
#define ITEMS_FLAG     0x0200 /* fields or declarations */
#define FIELDS_FLAGS   (COMMA_FLAG | ITEMS_FLAG | CALC_FLAG)
#define BRACED_FLAGS   (TERM_FLAG | ITEMS_FLAG) /* a block that ends after the brackets in it, like in `do { x; y }` */
#define MAX_COLUMN     0x01ff
/* Marks with a column */
#define LET_FLAG       0x2000 /* a `let` in a term */
#define DONE_FLAG      0x1000 /* a `let` whose `;` has been read; what follows can still be on a line in its column */
#define ALTERNATIVES_FLAG 0x8000 /* the first `|` of a list of alternatives; one that is further left belongs to something else */

enum Kind {
  K_PAREN = 1, K_BRACKET, K_BRACE, K_BRACES, K_ANGLE, K_GUILLEMET, K_QUOTIENT, K_FLOOR, K_CEIL, K_LIE, K_INNER,
  K_CORNER, K_STRICT, K_NORM,
  K_NEG_SUCC,
  K_QUOTATION, /* the parenthesis of a quotation with commands in column 0 */
  /* These aren't brackets, but tell what may follow in the current item. */
  K_HEAD,         /* the head of a quantifier or `match`: a `,` in it doesn't end a block */
  K_IF,           /* an `else` */
  K_TRY,          /* a `catch` or `finally` */
  K_LOOP,         /* a `do` that isn't an argument */

  K_PATTERN,      /* a `|` that is followed by what to do if a pattern doesn't match */
  K_LIST,         /* a `,` */
  K_TERMS,        /* the same, but the terms can't have names */
  K_NAME,         /* a `:` */
  K_SIGNATURE,    /* the `:=` of a declaration */
  K_REC,          /* `let rec`, which can have a `termination_by` */
  K_BINDERS,      /* binders that can be patterns */
  K_MESSAGE,      /* a string with `{…}` */
};

static inline bool is_block(uint16_t e) { return !(e & BRACKET_FLAG); }
static inline bool is_let(uint16_t e) { return (e & BRACKET_FLAG) && (e & LET_FLAG); }
static inline bool is_done(uint16_t e) { return is_let(e) && (e & DONE_FLAG); }
static inline bool is_alternatives(uint16_t e) { return (e & BRACKET_FLAG) && (e & ALTERNATIVES_FLAG); }
static inline bool is_mark(uint16_t e) { return (e & BRACKET_FLAG) && (e & ~BRACKET_FLAG) >= K_HEAD; }
static inline uint16_t column_of(uint16_t e) { return e & MAX_COLUMN; }
static inline uint16_t bracket(enum Kind k) { return BRACKET_FLAG | k; }
static inline void push_block(struct Scanner *s, uint32_t column, uint16_t flags) {
  array_push(&s->open, (uint16_t)(column < MAX_COLUMN ? column : MAX_COLUMN) | flags);
}

static enum Kind closer_kind(int32_t c) {
  switch (c) {
    case ')': return K_PAREN;
    case ']': return K_BRACKET;
    case '}': return K_BRACE;
    case 0x27e9: return K_ANGLE;
    case 0x203a: return K_GUILLEMET;
    case 0x27e7: return K_QUOTIENT;
    case 0x230b: return K_FLOOR;
    case 0x2309: return K_CEIL;
    case 0x2046: return K_LIE;
    case 0x27eb: return K_INNER;
    case 0x231d: return K_CORNER;
    case 0x2984: return K_STRICT;
    default: return 0;
  }
}

/* Lean closes `{{` with `}}`. */
static bool matches(uint16_t e, enum Kind k) {
  return e == bracket(k) || (k == K_BRACE && e == bracket(K_BRACES)) || (k == K_PAREN && e == bracket(K_QUOTATION));
}

/* The index of the innermost open bracket of this kind, or 0. */
static uint32_t find_open(struct Scanner *s, enum Kind k) {
  for (uint32_t i = s->open.size - 1; i > 0; i--) if (matches(*array_get(&s->open, i), k)) return i;
  return 0;
}

/* The index of the innermost mark of this kind that isn't outside of a bracket, or 0. */
static uint32_t find_mark(struct Scanner *s, enum Kind k) {
  for (uint32_t i = s->open.size - 1; i > 0; i--) {
    uint16_t e = *array_get(&s->open, i);
    if (e == bracket(k)) return i;
    if (!is_block(e) && !is_mark(e)) return 0;
  }
  return 0;
}

/* The same for a list of alternatives that a `|` in this column can belong to. */
static uint32_t find_alternatives(struct Scanner *s, uint32_t column) {
  for (uint32_t i = s->open.size - 1; i > 0; i--) {
    uint16_t e = *array_get(&s->open, i);
    if (is_alternatives(e) && column_of(e) <= column) return i;
    if (!is_block(e) && !is_mark(e)) return 0;
  }
  return 0;
}

static inline void push_mark(struct Scanner *s, uint32_t column, uint16_t flag) {
  array_push(&s->open, (uint16_t)(column < MAX_COLUMN ? column : MAX_COLUMN) | BRACKET_FLAG | flag);
}

/*
 * After an error, give up the current item of the innermost block that a line
 * with this indentation isn't a part of. If the parser hasn't accepted that for
 * a block, it has already left it.
 */
static bool abandon(struct Scanner *s, uint32_t indent) {
  for (uint32_t i = s->open.size - 1; i > 0; i--) {
    uint16_t *e = array_get(&s->open, i);
    if (!is_block(*e) || (*e & ABANDONED_FLAG)) continue;
    if (indent > column_of(*e)) return false;
    *e |= ABANDONED_FLAG;
    s->open.size = i + 1;
    return true;
  }
  return false;
}

static bool open_bracket(struct Scanner *s, TSLexer *lexer, enum Kind k, enum TokenType token) {
  array_push(&s->open, bracket(k));
  lexer->mark_end(lexer);
  lexer->result_symbol = token;
  return true;
}

/* Consume the closing bracket of the innermost entry. */
static bool close_bracket(struct Scanner *s, TSLexer *lexer, int32_t c) {
  uint16_t e = *array_back(&s->open);
  advance(lexer);
  if (e == bracket(K_BRACES) && lexer->lookahead == '}') advance(lexer);
  if ((c == 0x230b || c == 0x2309 || c == NORM_BAR) && lexer->lookahead == SUBSCRIPT_PLUS) advance(lexer);
  if (c == NORM_BAR && lexer->lookahead == 0x2091) advance(lexer);
  if (c == 0x27e7 && lexer->lookahead == '\'') advance(lexer);
  array_pop(&s->open);
  lexer->mark_end(lexer);
  lexer->result_symbol = CLOSE;
  return true;
}

/* ---------- layout (indent / dedent / newline) -------------------------- */

/* The `let` whose value the block at the index belongs to */
static uint32_t enclosing_let(const struct Scanner *scanner, uint32_t i) {
  while (--i > 0 && is_mark(*array_get(&scanner->open, i))) {
    const uint16_t e = *array_get(&scanner->open, i);
    if (is_let(e)) return column_of(e) < MAX_COLUMN && !is_done(e) ? i : 0;
  }
  return 0;
}

enum LayoutResult {
  LAYOUT_NONE,   /* no token; only whitespace was consumed */
  LAYOUT_TOKEN,
  LAYOUT_WORD,   /* no token, but the lexer has consumed the start of an identifier */
  LAYOUT_UNICODE_WORD, /* the same, and it isn't plain ASCII */
  LAYOUT_COMMENT, /* no token, but the lexer has consumed a `/-` */
  LAYOUT_RAW_STRING, /* the same for the `r` of a raw string */
  LAYOUT_STOP,   /* no token, but the lexer has moved past more than whitespace */
};

static bool is_closer(int32_t c) { return closer_kind(c) != 0; }

/* Characters that can only continue an expression, never start an item. */
static bool is_infix_start(int32_t c) {
  if (c == '|' || c == '=' || c == '>' || c == '+' || c == ',' || c == ':' || c == '^' || c == '%' || c == '\\') return true;
  if (c == '&' || c == 0xd7 /* × */ || c == 0x2022 /* • */ || c == 0x25b8 /* ▸ */) return true;
  if (c == 0x2190 /* ← */ || c == 0x2191 || c == 0x2193 || c == 0x21a5 || c == 0x21a7 || c == 0x21d1) return false;
  if (c >= 0x2192 && c <= 0x21ff) return true;
  if (c == 0x2200 || c == 0x2202 || c == 0x2203 || c == 0x2205 || c == 0x220f || c == 0x2210 || c == 0x2211
      || c == 0x221a || c == 0x222b || c == 0x22a4 || c == 0x22a5 || c == 0x22a2 || (c >= 0x22c0 && c <= 0x22c3)) return false;
  return c >= 0x2208 && c <= 0x22ff;
}

/* Keywords that continue the statement above them when in the same column. */
static bool is_continuation_word(const char *w) {
  static const char *const words[] = {"else", "then", "with", "from", "where", "using", "at", "generalizing", "deriving",
    "extends", "termination_by", "decreasing_by", "partial_fixpoint", "do", "in", "catch", "finally", "until", NULL};
  return is_one_of(w, words);
}

/* Commands that can be indented in a `mutual` block. They aren't the start of a tactic. */
static bool is_declaration_word(const char *w) {
  static const char *const words[] = {"def", "theorem", "lemma", "abbrev", "instance", "inductive", "structure", "class", "example", "private", "protected",
    "partial", "noncomputable", "public", NULL};
  return is_one_of(w, words);
}

/* The keywords at the start of a file. */
static bool is_header_word(const char *w) {
  return !strcmp(w, "import") || !strcmp(w, "module") || !strcmp(w, "prelude");
}

/* ---------- lookahead ---------------------------------------------------- */

/*
 * What a `(`, `{`, or `let` is the start of can often only be told from what
 * comes after it. These functions look at the characters up to there, so that
 * the grammar doesn't need any conflicts. In doubt, the answer is the more
 * common case.
 */
#define MAX_LOOKAHEAD 2000
/* The scanner looks at the line after a run of comments before each of them, so this would be quadratic without a limit. */
#define MAX_COMMENTS 100

/*
 * Consume an identifier, string, comment, or any other character. Returns the
 * first character, or a space for a comment.
 */
static int32_t look(TSLexer *lexer, char word[32]) {
  int32_t c = lexer->lookahead;
  word[0] = 0;
  if (is_id_first(c)) {
    scan_word(lexer, word);
    if (c == 'r' && !word[1] && (lexer->lookahead == '"' || lexer->lookahead == '#')) {
      word[0] = 0;
      skip_raw_string(lexer);
      return '"';
    }
    return c;
  }
  advance(lexer);
  /* `'('`, but not `xs[i]'(h)`; the first quote can be skipped in both. */
  if (c == '\'' && !is_id_first(lexer->lookahead) && lexer->lookahead != ID_BEGIN_ESCAPE) {
    c = lexer->lookahead;
    advance(lexer);
    if (c == '\\') {
      advance(lexer);
      for (int n = 0; n < 10 && is_id_rest(lexer->lookahead) && lexer->lookahead != '\''; n++) advance(lexer);
    }
    if (lexer->lookahead == '\'') { advance(lexer); return '\''; }
  }
  if (c == ID_BEGIN_ESCAPE) {
    while (!lexer->eof(lexer) && lexer->lookahead != ID_END_ESCAPE && lexer->lookahead != '\n') advance(lexer);
    advance(lexer);
  } else if (c == '"') {
    while (!lexer->eof(lexer) && lexer->lookahead != '"') {
      if (lexer->lookahead == '\\') advance(lexer);
      advance(lexer);
    }
    advance(lexer);
  } else if (c == '-' && lexer->lookahead == '-') {
    while (!lexer->eof(lexer) && lexer->lookahead != '\n') advance(lexer);
    return ' ';
  } else if (c == '/' && lexer->lookahead == '-') {
    advance(lexer);
    scan_block_comment_body(lexer);
    return ' ';
  }
  return c;
}

static bool is_opener(int32_t c) {
  return c == '(' || c == '[' || c == '{' || c == 0x27e8 || c == 0x2983 || c == 0x2039 || c == 0x2045 || c == 0x27ea || c == 0x27e6 || c == 0x230a
    || c == 0x2308 || c == 0x231c;
}
static bool is_space(int32_t c) { return c == ' ' || c == '\n' || c == '\r' || c == '\t'; }

/* The start of a term */
static bool is_term_word(const char *w) {
  static const char *const words[] = {"let", "letI", "have", "haveI", "show", "suffices", "if", "match", "fun", "do", "by", "return", "for", "unless", "while",
    "calc", "nomatch", NULL};
  return is_one_of(w, words);
}

/* Is the next token a `×`, or an arrow? There can be more binders before that. */
static bool skip_to_close(TSLexer *lexer);
static bool at_arrow(TSLexer *lexer, bool arrow) {
  while (is_space(lexer->lookahead)) advance(lexer);
  const int32_t c = lexer->lookahead;
  if (c != '-' && c != 0x2192 && c != 0xd7) return false;
  advance(lexer);
  if (c == '-') return arrow && lexer->lookahead == '>';
  /* Not `→ₗ` or `×ˢ` */
  return (c == 0xd7 || arrow) && (is_space(lexer->lookahead) || lexer->lookahead == '\'' || lexer->lookahead == '(' || is_id_first(lexer->lookahead));
}

/* Move past the closing bracket of the current one. */
static bool skip_to_close(TSLexer *lexer) {
  char word[32];
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    int32_t c = look(lexer, word);
    if (is_opener(c)) depth++;
    else if (closer_kind(c) && depth-- == 0) return true;
  }
  return false;
}

/* After a `(`: does an option like `priority := high` follow? */
static bool at_config(TSLexer *lexer) {
  static const char *const words[] = {
    "priority", "name", "kind", "behavior", "default_instances", "motive", "generalizing", "dependent", "meta", "withAnonymousAntiquot", NULL};
  char word[32];
  scan_word(lexer, word);
  while (is_space(lexer->lookahead)) advance(lexer);
  if (lexer->lookahead != ':' || !is_one_of(word, words)) return false;
  advance(lexer);
  return lexer->lookahead == '=';
}

/*
 * After a `(`: do the names of a binder follow? In a term, it has to be one of `(x : α) → β`. `word` is the first
 * name if it has been read already, or empty.
 */
static bool at_binder(TSLexer *lexer, char word[32], bool pattern, bool arrow) {
  bool constructor = false; /* `(some x)` */
  unsigned names = 0;
  if (word[0]) {
    if (lexer->lookahead == '.' || is_term_word(word)) return false;
    names = 1;
  }
  for (;; names++) {
    if (names == 1) constructor = !strcmp(word, "some") || !strcmp(word, "succ");
    while (is_space(lexer->lookahead)) advance(lexer);
    if (lexer->lookahead == '$') advance(lexer);
    if (!is_id_first(lexer->lookahead) && lexer->lookahead != ID_BEGIN_ESCAPE) break;
    look(lexer, word);
    if (lexer->lookahead == '.' || is_term_word(word)) return false;
  }
  if (names == 0) return false;
  if (lexer->lookahead == ')') return pattern && !constructor;
  if (lexer->lookahead == 0x2984) { advance(lexer); return at_arrow(lexer, arrow); }
  if (lexer->lookahead != ':') return false;
  advance(lexer);
  if (lexer->lookahead == '=') return pattern;
  if (lexer->lookahead == ':') return false;
  return pattern || (skip_to_close(lexer) && at_arrow(lexer, arrow));
}

/*
 * After a `(` and a name: is this an argument like `discharger := simp; rfl`, whose value is a list of tactics, or a
 * binder?
 */
static bool is_tactic_config_word(const char *w) { return !strcmp(w, "discharger") || !strcmp(w, "disch") || !strcmp(w, "norm"); }
static enum TokenType tactic_config_kind(TSLexer *lexer, char word[32], bool binder, bool arrow) {
  const bool norm = !strcmp(word, "norm");
  while (is_space(lexer->lookahead)) advance(lexer);
  if (lexer->lookahead != ':') return binder && at_binder(lexer, word, false, arrow) ? BINDER_LPAREN : LPAREN;
  advance(lexer);
  if (lexer->lookahead != '=') return binder && skip_to_close(lexer) && at_arrow(lexer, arrow) ? BINDER_LPAREN : LPAREN;
  if (!norm) return TACTIC_LPAREN;
  /* This can also be a term, so look for something that only tactics have. */
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    const int32_t c = look(lexer, word);
    if (is_opener(c)) depth++;
    else if (closer_kind(c)) { if (depth-- == 0) break; }
    else if (c == ';') return TACTIC_LPAREN;
  }
  return LPAREN;
}

/* Skip the rest of a bracket. Were there commas in it? */
static bool has_comma(TSLexer *lexer) {
  char word[32];
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    const int32_t c = look(lexer, word);
    if (is_opener(c)) depth++;
    else if (closer_kind(c)) { if (depth-- == 0) return false; }
    else if (c == ',' && depth == 0) return true;
  }
  return true;
}

/* After `cases` or `rcases`: is there a `,` before the `with`? */
static bool has_targets(TSLexer *lexer) {
  char word[32];
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    const int32_t c = look(lexer, word);
    if (is_opener(c)) depth++;
    else if (closer_kind(c)) { if (depth-- == 0) return false; }
    else if (depth > 0) continue;
    else if (c == ',') return true;
    else if (c == ';' || c == '\n' || !strcmp(word, "with")) return false;
  }
  return false;
}

/* After a `|`: is this an alternative like `x => y` on the same line? */
static bool at_alternative(TSLexer *lexer) {
  char word[32];
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    const int32_t c = look(lexer, word);
    if (is_opener(c)) depth++;
    else if (closer_kind(c)) { if (depth-- == 0) return false; }
    else if (depth > 0) continue;
    else if (c == 0x21a6 || (c == '=' && lexer->lookahead == '>')) return true;
    else if (c == ';' || c == '\n' || c == 0x3bb || (c == ':' && lexer->lookahead == '=') || is_term_word(word)) return false;
  }
  return false;
}

/* After a `{`: which kind of it is this? */
static enum TokenType brace_kind(TSLexer *lexer, bool pattern) {
  char word[32];
  bool only_names = true, typed = false, comma = false, lines = false;
  unsigned names = 0;
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    int32_t c = look(lexer, word);
    if (is_space(c)) { lines |= c == '\n' && depth == 0 && names > 0 && only_names && !comma && !typed; continue; }
    if (is_opener(c)) { depth++; only_names &= typed; continue; }
    if (closer_kind(c)) {
      if (depth-- > 0) continue;
      if (lines && names > 1 && only_names && !typed && !comma) return FIELDS_LBRACE;
      return only_names && names > 0 && !comma && (pattern || (typed && at_arrow(lexer, true))) ? BINDER_LBRACE : LBRACE;
    }
    if (depth > 0) continue;
    if (c == '<' && lexer->lookahead == '|') { advance(lexer); only_names = false; continue; }
    if (c == ':') {
      if (lexer->lookahead == '=') return FIELDS_LBRACE;
      if (lexer->lookahead == ':') { advance(lexer); only_names = false; continue; }
      if (comma && !typed && only_names) return FIELDS_LBRACE;
      if (pattern && only_names && names > 0) return BINDER_LBRACE;
      typed = true;
    }
    else if (c == '.' && lexer->lookahead == '.') {
      advance(lexer);
      if (lexer->lookahead != '.') return FIELDS_LBRACE;
    }
    else if (c == '|') { if (lexer->lookahead != '|') return LBRACE; advance(lexer); }
    else if (c == '/' && lexer->lookahead == '/') return LBRACE;
    else if (c == ',') comma |= !typed;
    else if (typed) continue;

    else if (!strcmp(word, "with")) return UPDATE_LBRACE;
    else if (word[0] || c == ID_BEGIN_ESCAPE) names++;
    else only_names = false;
  }
  return LBRACE;
}

/*
 * After `let`: does a pattern follow, and not a name? `some x` in
 * `let some x := y` is one if there is a `←` instead of the `:=`, or if there
 * is a `|` after the value. Otherwise this defines a function. `word` has been
 * read already.
 */
static bool at_pattern(TSLexer *lexer, uint16_t column, char word[32]) {
  int32_t c;
  while (lexer->lookahead == '.') { advance(lexer); look(lexer, word); }
  if (lexer->lookahead == '@') return true;
  bool args = !strcmp(word, "none") || !strcmp(word, "true") || !strcmp(word, "false"), value = false, typed = false, tuple = false;
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    c = look(lexer, word);
    if (depth == 1 && !value && !typed) {
      /* `some (x, y)` */
      if (c == ',' && tuple) return true;
      if (c == ':') tuple = false;
    }
    if (depth == 0) tuple = c == '(';
    if (c == '\n' && value) {
      uint16_t indent = 0;
      while (lexer->lookahead == ' ') { advance(lexer); indent++; }
      if ((indent < column || (indent == column && lexer->lookahead != '|')) && lexer->lookahead != '\n') return false;
    }
    if (is_space(c)) continue;
    if (c == '+' && !args && !value && !typed) return true;
    if (is_opener(c)) { depth++; args = true; continue; }
    if (closer_kind(c)) { if (depth-- == 0) return false; continue; }
    if (depth > 0) continue;
    if (c == ';') return false;
    if (c == '|') {
      if (lexer->lookahead == '|' || lexer->lookahead == '>') { advance(lexer); continue; }
      return value;
    }
    if (value) { if (!strcmp(word, "match")) return false; continue; }
    if (c == ':') {
      if (lexer->lookahead == ':') return true;
      if (lexer->lookahead == '=') { if (!args) return false; value = true; continue; }
      if (!args) return false;
      typed = true;
    }
    else if (c == 0x2190 || (c == '<' && lexer->lookahead == '-')) return args && !typed;
    else if (c == ',' && !typed) return true;
    else args = true;
  }
  return false;
}

/* Is the lexer at the start of a command? Reads the first word. */
static bool at_command(TSLexer *lexer) {
  int32_t c = lexer->lookahead;
  if (c == '@' || c == '#') {
    advance(lexer);
    return c == '@' ? lexer->lookahead == '[' : lexer->lookahead >= 'a' && lexer->lookahead <= 'z';
  }
  if (c < 'a' || c > 'z') return false;
  char word[32];
  scan_word(lexer, word);
  return is_command_word(word) && lexer->lookahead != '.';
}

/*
 * What is in a quotation? If a part of a command is optional or repeated, like
 * in `` `($[$doc]? def $x := $y) ``, it is read as a list of tokens.
 */
enum QuotationKind { Q_OTHER, Q_COMMANDS, Q_TOKENS };
static enum QuotationKind quotation_kind(TSLexer *lexer) {
  char word[32];
  bool command = false;
  while (is_space(lexer->lookahead)) advance(lexer);
  if (lexer->lookahead == '$') {
    /* `$mods:declModifiers def …` */
    advance(lexer);
    if (lexer->lookahead == '[') return Q_TOKENS;
    scan_word(lexer, word);
    if (lexer->lookahead != ':') return Q_OTHER;
    advance(lexer);
    scan_word(lexer, word);
    while (is_space(lexer->lookahead)) advance(lexer);
    return at_command(lexer) ? Q_TOKENS : Q_OTHER;
  }
  if (lexer->lookahead == '@') {
    advance(lexer);
    command = lexer->lookahead == '[';
  } else {
    scan_word(lexer, word);
    command = lexer->lookahead == ' ' && (is_command_word(word) || !strcmp(word, "deriving"));
    if (lexer->lookahead == '%') { advance(lexer); return lexer->lookahead == ' ' ? Q_TOKENS : Q_OTHER; }
  }
  if (!command) return Q_OTHER;
  /* These aren't commands in the grammar, but `open x in y` and `set_option x y in z` are terms. */
  const bool option = !strcmp(word, "set_option"), prefix = option || !strcmp(word, "open");
  while (option && lexer->lookahead == ' ') advance(lexer);
  if (option && lexer->lookahead == '$') return Q_TOKENS;
  for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
    int32_t c = look(lexer, word);
    if (prefix && depth == 0 && !strcmp(word, "in")) return Q_OTHER;
    if (c == '$' && lexer->lookahead == '[' && depth == 0) return Q_TOKENS;
    if (is_opener(c)) depth++;
    else if (closer_kind(c) && depth-- == 0) break;
  }
  return prefix ? Q_TOKENS : Q_COMMANDS;
}

/*
 * Layout tokens are zero-width and end before any whitespace. Ending two
 * blocks at once, or ending one and separating the next item, takes several
 * tokens at one position, so none of them may consume the line break.
 */
/* The column of a line break plus 1, or 0 if the lexer isn't at one. */
static uint16_t line_end(TSLexer *lexer) {
  return lexer->lookahead == '\n' || lexer->lookahead == '\r' ? (uint16_t)lexer->get_column(lexer) + 1 : 0;
}

/* `closing` are the valid tokens without those that `scan` hides, for what a command or the end of the file ends. */
static enum LayoutResult scan_layout(struct Scanner *scanner, TSLexer *lexer, const bool *valid, const bool *closing) {
#define EMIT(token) do { lexer->result_symbol = (token); return LAYOUT_TOKEN; } while (0)
  /* The parser needs an error to insert the missing bracket, and the token that comes after it. */
  static const bool after_unclosed[ERROR_SENTINEL + 1] = {
    [CLOSE] = true, [DEDENT] = true, [COMMAND_START] = true, [END_OF_FILE] = true};
  const bool unclosed = valid[MISSING_CLOSE];
  if (unclosed) valid = closing = after_unclosed;
  lexer->mark_end(lexer);
  const uint16_t item = valid[NEWLINE] ? line_end(lexer) : 0;
  /* Back at a command after an error: forget what the broken one has left open. */
  if (valid[ABANDONED_COMMAND] && scanner->open.size > 1) { scanner->open.size = 1; EMIT(ABANDONED_COMMAND); }
  if (valid[IN_PAREN] || valid[IN_BRACKET] || valid[IN_BRACE]) {
    enum TokenType t = valid[IN_PAREN] ? IN_PAREN : valid[IN_BRACKET] ? IN_BRACKET : IN_BRACE;
    array_push(&scanner->open, bracket(t == IN_PAREN ? K_PAREN : t == IN_BRACKET ? K_BRACKET : K_BRACE));
    EMIT(t);
  }
  if (valid[HEAD_START]) { array_push(&scanner->open, bracket(K_HEAD)); EMIT(HEAD_START); }
  if (valid[HEAD_END]) {
    uint32_t i = find_mark(scanner, K_HEAD);
    if (i) scanner->open.size = i;
    EMIT(HEAD_END);
  }
  if (valid[TRY_START]) { array_push(&scanner->open, bracket(K_TRY)); EMIT(TRY_START); }
  if (valid[SIGNATURE_START]) {
    uint32_t i = scanner->open.size - 1;
    while (is_mark(*array_get(&scanner->open, i))) i--;
    /* An antiquotation can stand for a whole declaration: `let rec $d; x` */
    if (lexer->lookahead != ';' || (is_block(*array_get(&scanner->open, i)) && (*array_get(&scanner->open, i) & ITEMS_FLAG))) {
      array_push(&scanner->open, bracket(K_SIGNATURE));
      EMIT(SIGNATURE_START);
    }
  }
  if (valid[LOOP_START]) { array_push(&scanner->open, bracket(K_LOOP)); EMIT(LOOP_START); }
  if (valid[IF_START]) {
    char word[32] = {0};
    array_push(&scanner->open, bracket(K_IF));
    while (is_space(lexer->lookahead)) advance(lexer);
    if (is_id_first(lexer->lookahead)) scan_word(lexer, word);
    if (strcmp(word, "let")) EMIT(IF_START);
    push_mark(scanner, MAX_COLUMN, LET_FLAG);
    EMIT(IF_LET_START);
  }

  /* `/- … -/ def f := x` */
  const bool commented = scanner->comment && scanner->comment == (uint16_t)lexer->get_column(lexer);
  uint32_t indent = 0;
  bool newline = false, comment = false, minus = false, space = false;
  unsigned comments = 0;
  for (;;) {
    int32_t c = lexer->lookahead;
    if (lexer->eof(lexer)) { newline = true; indent = 0; break; }
    if (c == '\n') { indent = 0; newline = true; }
    else if (c == ' ') indent++;
    else if (c == '\t') indent += 8;
    else if (c == '-') {
      uint32_t column = newline ? indent : lexer->get_column(lexer);
      advance(lexer);
      if (lexer->lookahead != '-') { minus = true; indent = column; break; }
      /* Line comments don't take part in layout; look at the next line. */
      if (!newline || ++comments > MAX_COMMENTS) return LAYOUT_STOP;
      comment = true;
      while (lexer->lookahead != '\n' && !lexer->eof(lexer)) advance(lexer);
      continue;
    }
    else if (c != '\r') break;
    space = true;
    lexer->advance(lexer, !comment);
  }

  char word[32] = {0};
  enum LayoutResult none = comment || minus ? LAYOUT_STOP : LAYOUT_NONE;
  const bool eof = lexer->eof(lexer);
  const int32_t c = minus ? '-' : lexer->lookahead;

  /* The innermost block or bracket, and the innermost block. */
  uint32_t inner = scanner->open.size - 1;
  while (is_mark(*array_get(&scanner->open, inner))) inner--;
  const bool in_head = find_mark(scanner, K_HEAD) > inner;
  const uint16_t entry = *array_get(&scanner->open, inner);
  uint32_t outer = inner;
  while (!is_block(*array_get(&scanner->open, outer))) outer--;
  const bool nested = inner > 0;
  const bool block = nested && is_block(entry);
  const bool fields = entry & COMMA_FLAG;
  const uint16_t top = column_of(*array_get(&scanner->open, outer));
  /* A new block has to be deeper than the line that it is in, but not necessarily deeper than an inline block. */
  uint32_t line = outer;
  while (line > 0 && (!is_block(*array_get(&scanner->open, line)) || (*array_get(&scanner->open, line) & (INLINE_FLAG | TERM_FLAG)))) line--;
  const uint16_t base = column_of(*array_get(&scanner->open, line));
#define POP() do { scanner->open.size = inner; } while (0)
#define NEXT_ITEM() do { \
    scanner->open.size = inner + 1; \
    *array_back(&scanner->open) &= ~ABANDONED_FLAG; \
    scanner->item = item; \
    EMIT(NEWLINE); \
  } while (0)
/* End the innermost block or bracket, or give up what the parser is reading if it can't end here. */
#define CLOSE_ONE() do { \
    if (block ? closing[DEDENT] : closing[CLOSE]) { POP(); EMIT(block ? DEDENT : UNCLOSED); } \
    if (abandon(scanner, 0)) EMIT(ABANDONED_ITEM); \
    scanner->open.size = 1; \
    EMIT(ABANDONED_COMMAND); \
  } while (0)

  /* A command keyword in column 0 ends everything that is still open, even
     brackets. If the grammar doesn't allow a command here, the token makes the
     parser recover at the top level instead of reading on. */
  const bool in_code = valid[SCANNED_IDENT] || valid[DEDENT] || valid[NEWLINE] || valid[BLOCK_START] || valid[COMMAND_START] || valid[CLOSE]
    || valid[ALTERNATIVES_START] || valid[FIELDS_START] || valid[CALC_START] || valid[INDENT] || valid[ITEMS_START];
  /* The parser has accepted a token that doesn't fit, see "Follow sets" in the grammar. */
  if (valid[NEVER] && !in_code) {
    if (!newline || scanner->item == NO_RECOVERY) return none;
    if (abandon(scanner, indent)) EMIT(ABANDONED_ITEM);
    if (eof) EMIT(ABANDONED_COMMAND);
    if (indent > 0 || minus) return none;
    if (!at_command(lexer)) return LAYOUT_STOP;
    scanner->open.size = 1;
    EMIT(ABANDONED_COMMAND);
  }
  /* So does the end of the file (see below for why this is one by one). */
  if (eof && in_code) {
    if (nested) CLOSE_ONE();
    /* If something is still missing, the parser can insert it before this token, like before a command. */
    if (valid[END_OF_FILE] || !valid[COMMAND_START]) EMIT(END_OF_FILE);
  }
  bool word_read = false, ascii = true;
  uint32_t word_length = 0; /* `word` only has the first 31 characters */
#define READ_WORD() do { \
    if (word_read) break; \
    word_read = true; \
    ascii = scan_long_word(lexer, word, &word_length); \
    const bool raw = word[0] == 'r' && !word[1] && (lexer->lookahead == '"' || lexer->lookahead == '#'); \
    none = comment || (ascii && !raw && lexer->lookahead == '"') ? LAYOUT_STOP \
      : raw ? LAYOUT_RAW_STRING : ascii ? LAYOUT_WORD : LAYOUT_UNICODE_WORD; \
  } while (0)
/* Consume the word. Its token can't start before a comment, so read that one first. */
#define EMIT_WORD(token) do { \
    if (comment) return LAYOUT_STOP; \
    lexer->mark_end(lexer); \
    EMIT(token); \
  } while (0)
  const bool deeper = newline && indent > 0;
  const bool at_top = !nested && valid[COMMAND_START] && (newline || !valid[SCANNED_IDENT])
    && !(deeper && (valid[BLOCK_START] || valid[INDENT] || valid[ITEMS_START]));
  /* The commands in a quotation can be indented. */
  const bool in_quotation = entry == bracket(K_QUOTATION) && newline && valid[COMMAND_START];
  const bool in_column_0 = in_quotation || (newline && indent == 0 && !(valid[DEDENT] && block && top > 0 && !(entry & COMMA_FLAG)));
  const bool after_comment = commented && !newline && !nested && closing[COMMAND_START];
  /* `def f :=⏎let x := y⏎x` */
  bool needs_body = false;
  for (uint32_t i = inner + 1; i < scanner->open.size; i++) {
    const uint16_t e = *array_get(&scanner->open, i);
    needs_body |= is_let(e) && !is_done(e) && column_of(e) == 0;
  }
  if (!eof && !minus && in_code && (in_column_0 || at_top || after_comment)) {
    const bool only_command = !nested && valid[COMMAND_START] && !valid[CLOSE] && !valid[SCANNED_IDENT] && !valid[INDENT] && !valid[BLOCK_START];
    /* Looking up the column is slow, so only do it at the start of a file, where there is no line break. */
    const bool line_start = newline || (only_command && lexer->get_column(lexer) == 0);
    bool command = false;
    if (c == '@' || c == '#') {
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return none;
      advance(lexer);
      command = c == '@' ? lexer->lookahead == '[' : lexer->lookahead >= 'a' && lexer->lookahead <= 'z';
      if (command && c == '#' && !(newline && indent == 0) && !after_comment && !(only_command && line_start)) command = false; /* `#s` is also a prefix operator */
      if (!command) return LAYOUT_STOP;
    } else if (c >= 'a' && c <= 'z') {
      READ_WORD();
      command = lexer->lookahead != '.' && (is_command_word(word)
        /* Most commands that are defined in Lean contain a `_`. */
        || (newline && valid[COMMAND_START] && !valid[INDENT] && !(in_quotation && valid[BLOCK_START]) && (!block || top > 0) && !is_continuation_word(word)
          /* No command goes on in column 0 with another word. */
          && (has_underscore(word) || (!nested && newline && indent == 0 && valid[SCANNED_IDENT] && !valid[BLOCK_START] && !valid[ITEMS_START] && !is_term_word(word) && !needs_body))));
      /* `public meta import` belongs to the header of the file, and `deriving` usually to the declaration. */
      while (!strcmp(word, "public") || !strcmp(word, "meta") || !strcmp(word, "deriving")) {
        bool deriving = word[0] == 'd';
        if (lexer->lookahead != ' ') { if (deriving) return LAYOUT_STOP; break; }
        while (lexer->lookahead == ' ') advance(lexer);
        scan_word(lexer, word);
        if (!strcmp(word, "import")) return LAYOUT_STOP;
        if (deriving) {
          if (strcmp(word, "instance") && strcmp(word, "noncomputable")) return LAYOUT_STOP;
          command = true; break;
        }
      }
    }
    if (command && entry == bracket(K_QUOTATION)) {
      scanner->open.size = inner + 1;
      scanner->item = NO_RECOVERY;
      if (valid[COMMAND_START]) EMIT(COMMAND_START);
      return LAYOUT_STOP;
    }
    if (command) {
      /* Close the blocks one by one even if the grammar doesn't allow it here:
         tree-sitter only looks back a few levels when it recovers, too few to
         get from a nested block to the top level at once. */
      if (nested) CLOSE_ONE();
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return LAYOUT_STOP;
      scanner->open.size = 1;
      scanner->item = 0;
      scanner->comment = 0;
      EMIT(COMMAND_START);
    }
    /* An unknown command: the parser recovers after this token. */
    if (only_command && line_start && word_read && !is_continuation_word(word) && !is_header_word(word)) EMIT(COMMAND_START);
  }

  /* A doc comment in column 0 belongs to the next command, so it ends everything as well,
     except the list in `@[to_additive /-- … -/]`. */
  const bool attributes = inner == 1 && entry == bracket(K_BRACKET);
  if (c == '/' && in_code && in_column_0 && (nested || unclosed) && !block && !attributes && !comment) {
    advance(lexer);
    if (lexer->lookahead != '-') return LAYOUT_STOP;
    advance(lexer);
    if (lexer->lookahead == '-' || lexer->lookahead == '!') {
      if (in_quotation) { scanner->open.size = inner + 1; scanner->item = NO_RECOVERY; EMIT(COMMAND_START); }
      if (nested) CLOSE_ONE();
      EMIT(COMMAND_START);
    }
    return LAYOUT_COMMENT;
  }

  if (c != '|' && c != '%' && valid[BINDERS_START]) { array_push(&scanner->open, bracket(K_BINDERS)); EMIT(BINDERS_START); }
  const bool binders = *array_back(&scanner->open) == bracket(K_BINDERS) || valid[MORE_BINDERS];
  /* `$x:kind` */
  if (*array_back(&scanner->open) == bracket(K_BINDERS) && valid[BINDERS_END] && !(c == ':' && !space && valid[ANTIQUOT_KIND])) {
    static const int32_t after[] = {',', ':', '=', 0x21a6, '<', '>', 0x2208, 0x2209, 0x2264, 0x2265, 0x2260, 0x2286, 0x2282, 0x2287, 0x2283, 0x2202};
    bool at_end = false;
    for (unsigned i = 0; i < sizeof after / sizeof *after; i++) at_end |= c == after[i];
    if (c == 'i' || c == 'w') { READ_WORD(); at_end = !strcmp(word, "in") || !strcmp(word, "with"); }
    if (at_end) { scanner->open.size--; EMIT(BINDERS_END); }
  }
  /* Is the next `:=`, `|`, or `where` the start of the value of a declaration? */
  bool at_value = false;
  if (valid[VALUE_START]) {
    uint32_t i = scanner->open.size - 1;
    while (i > inner && (*array_get(&scanner->open, i) == bracket(K_HEAD) || *array_get(&scanner->open, i) == bracket(K_IF)
        || is_done(*array_get(&scanner->open, i)) || (c != '|' && is_alternatives(*array_get(&scanner->open, i))))) i--;
    at_value = i > inner && *array_get(&scanner->open, i) == bracket(K_SIGNATURE);
  }

  if (block && (entry & BRACED_FLAGS) == BRACED_FLAGS && valid[DEDENT] && c != '/') { POP(); EMIT(DEDENT); }

  /* Ends by indentation come before anything that a keyword could mean. */
  bool goes_on = false;
  if (newline && !minus && block && (entry & (TERM_FLAG | INLINE_FLAG)) && indent < top && (c == 'e' || c == 't' || c == 'c' || c == 'f')) {
    READ_WORD();
    const enum Kind k = !strcmp(word, "else") || !strcmp(word, "then") ? K_IF : !strcmp(word, "catch") || !strcmp(word, "finally") ? K_TRY : 0;
    goes_on = k && find_mark(scanner, k) > inner;
    /* `if a then do if b then⏎    c⏎  else` */
    if (entry & INLINE_FLAG) {
      for (uint32_t i = inner; i > 0 && (is_block(*array_get(&scanner->open, i)) || is_mark(*array_get(&scanner->open, i))); i--) {
        goes_on &= *array_get(&scanner->open, i) != bracket(k);
      }
    }
  }
  /* After the name of a tactic, a `|` only belongs to it if it is further right than those around it. */
  bool starts = valid[ALTERNATIVES_START];
  if (starts && c == '|' && valid[TACTIC_NAME]) {
    const uint32_t i = find_alternatives(scanner, MAX_COLUMN);
    bool one_line = i && !newline;
    for (uint32_t k = i + 1; one_line && k < scanner->open.size; k++) {
      const uint16_t e = *array_get(&scanner->open, k);
      if (is_block(e) && !(e & INLINE_FLAG)) one_line = false;
    }
    if (one_line || (i && newline && column_of(*array_get(&scanner->open, i)) >= indent)) starts = false;
  }
  /* The last declaration of a `where` can have a `termination_by` in the column of the `where`. */
  if (newline && !minus && block && (entry & ITEMS_FLAG) && indent < top && valid[DEDENT] && (c == 't' || c == 'd')) {
    READ_WORD();
    goes_on = !strncmp(word, "termination_by", 14) || !strcmp(word, "decreasing_by");
  }
  /* The `finally` after the declarations of a `where` can be in their column. */
  if (newline && !minus && block && (entry & ITEMS_FLAG) && indent == top && valid[DEDENT] && c == 'f' && !find_mark(scanner, K_TRY)) {
    READ_WORD();
    if (!strcmp(word, "finally")) { POP(); EMIT(DEDENT); }
  }
  /* `by simp⏎  using x` */
  if (newline && !minus && block && (entry & INLINE_FLAG) && !(entry & (TERM_FLAG | ITEMS_FLAG)) && indent < top && c == 'u') {
    READ_WORD();
    uint32_t i = inner - 1;
    while (i > 0 && !is_block(*array_get(&scanner->open, i))) i--;
    goes_on = !strcmp(word, "using") && indent > column_of(*array_get(&scanner->open, i));
  }
  const bool less = !goes_on && newline && block && !fields && indent < top && valid[DEDENT]
    && !(c == '|' && (starts ? indent + 1 >= base : find_alternatives(scanner, indent) > inner));
  if (!less && !eof && !minus) {
    if (c == '|') {
      const uint32_t column = newline ? indent : lexer->get_column(lexer);
      lexer->advance(lexer, false);
      const int32_t n = lexer->lookahead;
      const bool bar = n != '|' && n != '>' && n != '-';
      if (bar && starts) {
        uint32_t i = find_mark(scanner, K_HEAD);
        if (i > inner) scanner->open.size = i;

        push_mark(scanner, column, ALTERNATIVES_FLAG);
        EMIT(ALTERNATIVES_START);
      }
      if (bar && valid[VALUE_START] && !valid[TERM_EXPECTED]) {
        /* `let f : a → b | x => y` */
        const uint32_t i = at_value ? find_mark(scanner, K_SIGNATURE) : *array_back(&scanner->open) == bracket(K_NAME) && (newline || at_alternative(lexer)) ? scanner->open.size - 1
          : fields && inner == scanner->open.size - 1 ? scanner->open.size : 0;
        if (i) { scanner->open.size = i; EMIT(VALUE_START); }
      }
      if (bar && !valid[PATTERN_BAR]) {
        uint32_t i = find_mark(scanner, K_PATTERN), j = find_alternatives(scanner, newline ? indent : MAX_COLUMN);
        const uint32_t last = find_alternatives(scanner, MAX_COLUMN);
        /* `| a => let (x, y) := z; x⏎| b => …` */
        if (i > inner && newline && is_let(*array_get(&scanner->open, i - 1)) && column_of(*array_get(&scanner->open, i - 1)) > indent
            && column_of(*array_get(&scanner->open, i - 1)) < MAX_COLUMN) i = 0;
        if (last > j && last > inner && valid[ALTERNATIVES_END]) { scanner->open.size = last; EMIT(ALTERNATIVES_END); }
        if (i > j && i > inner && valid[ELSE_BAR]) {
          if (comment) return LAYOUT_STOP;
          scanner->open.size = i;
          lexer->mark_end(lexer);
          EMIT(ELSE_BAR);
        }
        if (i > j && i < inner && block && newline && valid[DEDENT]) { POP(); EMIT(DEDENT); }
        if (j < i) j = i;
        if (j > 0 && j < inner && block && (newline ? indent <= top : (entry & INLINE_FLAG) || (i == j && (entry & TERM_FLAG))) && valid[DEDENT]) { POP(); EMIT(DEDENT); }
      }
      return LAYOUT_STOP;
    }
    if (c == 'e' || c == 'd' || c == 'c' || c == 'f') {
      READ_WORD();
      const enum Kind k = !strcmp(word, "else") ? K_IF : !strcmp(word, "do") ? K_LOOP
        : !strcmp(word, "catch") || !strcmp(word, "finally") ? K_TRY : 0;
      const uint32_t i = k ? find_mark(scanner, k) : 0;
      if (i > 0) {
        if (i < inner && block && valid[DEDENT]) { POP(); EMIT(DEDENT); }
        const enum TokenType t = k == K_IF ? ELSE : LOOP_DO;
        if (i > inner && k != K_TRY && valid[t]) {
          if (comment) return LAYOUT_STOP;
          scanner->open.size = i;
          if (t == ELSE && valid[ELSE_IF] && lexer->lookahead == ' ') {
            char next[32];
            lexer->mark_end(lexer);
            while (lexer->lookahead == ' ') advance(lexer);
            scan_word(lexer, next);
            EMIT(!strcmp(next, "if") ? ELSE_IF : ELSE);
          }
          EMIT_WORD(t);
        }
      }
    }
    /* `match f fun x =>⏎  y with`, `set x :=⏎  y with h` */
    if (c == 'w' && block && valid[DEDENT]) {
      const uint32_t i = find_mark(scanner, K_HEAD);
      READ_WORD();
      if (!strcmp(word, "with") && ((i > 0 && i < inner) || ((entry & TERM_FLAG) && !in_head))) { POP(); EMIT(DEDENT); }
    }
    /* `if x ← do f then` */
    if (c == 't' && block && valid[DEDENT]) {
      const uint32_t i = find_mark(scanner, K_IF);
      READ_WORD();
      if (!strcmp(word, "then") && i > 0 && i < inner) { POP(); EMIT(DEDENT); }
    }
    if (valid[VALUE_START] && (c == ':' || c == 'w') && at_value) {
      bool value;
      if (c == 'w') { READ_WORD(); value = !strcmp(word, "where"); }
      else { advance(lexer); value = lexer->lookahead == '='; }
      if (value) { scanner->open.size = find_mark(scanner, K_SIGNATURE); EMIT(VALUE_START); }
      if (c == ':') return LAYOUT_STOP;
    }
    /* `def f : T⏎  requires p⏎  ensures x => q := …`, `for x in xs invariant … do` */
    if (valid[SPECIFICATION_NAME] && (c == 'r' || c == 'e' || c == 't' || c == 'g' || c == 'i' || c == 'd')) {
      static const char *const contracts[] = {"requires", "ensures", "throws", "given", NULL};
      READ_WORD();
      const bool loop = !strcmp(word, "invariant") || !strcmp(word, "decreasing");
      if ((loop || is_one_of(word, contracts)) && (lexer->lookahead == ' ' || lexer->lookahead == '\n')) {
        /* `repeat` can have these as well, but nothing else before its body. */
        const bool repeat = loop && valid[BLOCK_START];
        uint32_t i = scanner->open.size - 1;
        while (i > inner && *array_get(&scanner->open, i) != bracket(loop ? K_LOOP : K_SIGNATURE)) i--;
        if (repeat || i > inner) {
          if (comment) return LAYOUT_STOP;
          if (repeat) array_push(&scanner->open, bracket(K_LOOP));
          else scanner->open.size = i + 1;
          EMIT_WORD(word[0] == 'g' ? GIVEN : SPECIFICATION_NAME);
        }
        if (i < inner && block && valid[DEDENT] && find_mark(scanner, loop ? K_LOOP : K_SIGNATURE)) { POP(); EMIT(DEDENT); }
      }
    }
    if ((valid[TERM_TACTIC] || valid[BLOCK_TACTIC]) && c >= 'a' && c <= 'z' && !(newline && (valid[NEWLINE] || valid[BLOCK_START]))) {
      READ_WORD();
      if (lexer->lookahead != '.') {
        if (is_term_tactic(word)) {
          if (!comment && is_list_tactic(word)) array_push(&scanner->open, bracket(word[0] == 'g' || word[0] == 'i' ? K_LIST : K_TERMS));
          else if (!comment && is_name_tactic(word)) {
            const bool induction = !strcmp(word, "cases"), targets = induction || !strcmp(word, "cases'") || !strcmp(word, "rcases") || !strcmp(word, "induction'");
            if (targets) {
              lexer->mark_end(lexer);
              array_push(&scanner->open, bracket(has_targets(lexer) ? K_LIST : K_NAME));
              EMIT(induction ? INDUCTION_TACTIC : TERM_TACTIC);
            }
            array_push(&scanner->open, bracket(K_NAME));
          }
          EMIT_WORD(!strcmp(word, "cases") || !strcmp(word, "induction") || !strcmp(word, "fun_cases") || !strcmp(word, "fun_induction")
            ? INDUCTION_TACTIC : TERM_TACTIC);
        }
        if (is_block_tactic(word)) EMIT_WORD(BLOCK_TACTIC);
      }
    }
    if (valid[PATTERN_START]) {
      if (is_id_first(c) || c == ID_BEGIN_ESCAPE) {
        if (!word_read) look(lexer, word);
        if (!strcmp(word, "rec") && valid[REC] && is_space(lexer->lookahead)) {
          if (!comment) array_push(&scanner->open, bracket(K_REC));
          EMIT_WORD(REC);
        }
        if (!strcmp(word, "mut")) return LAYOUT_STOP;
        if (valid[NAME_START] && !at_pattern(lexer, top, word)) {
          array_push(&scanner->open, bracket(K_NAME));
          EMIT(NAME_START);
        }
      }
      /* `have ⦃x⦄ (h : a) : b := c` */
      else if (c == 0x2983 && valid[NAME_START]) { array_push(&scanner->open, bracket(K_NAME)); EMIT(NAME_START); }
      else if (c == '$' && valid[NAME_START]) {
        /* `$x := $y | $z` */
        bool value = false, bar = false;
        for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer) && lexer->lookahead != '\n'; n++) {
          const int32_t d = look(lexer, word);
          if (is_opener(d)) depth++;
          else if (closer_kind(d) && depth-- == 0) break;
          else if (depth == 0 && d == ':' && lexer->lookahead == '=') value = true;
          else if (depth == 0 && d == ';') break;
          else if (depth == 0 && d == '|' && value && lexer->lookahead == ' ') { bar = true; break; }
        }
        if (!bar) EMIT(NAME_START);
      }
      else if (c == ':' || c == '|' || c == '+' || c == '-' || c == '=' || c == 0x2190) return LAYOUT_STOP;
      /* `tfae_have 1 → 2⏎| h => …` */
      bool number = is_digit_ascii(c);
      if (number) {
        /* `let 0 ← x | y` */
        while (is_digit_ascii(lexer->lookahead)) advance(lexer);
        while (lexer->lookahead == ' ') advance(lexer);
        number = lexer->lookahead != 0x2190;
      }
      array_push(&scanner->open, bracket(number ? K_NAME : K_PATTERN));
      EMIT(PATTERN_START);
    }
  }

/* The column of the next token, which might be a word that has been read already */
#define COLUMN() (newline || minus ? indent : lexer->get_column(lexer) - word_length)
  if (valid[FIELDS_START]) {
    push_block(scanner, COLUMN(), COMMA_FLAG | (newline ? 0 : INLINE_FLAG));
    EMIT(FIELDS_START);
  }
  if (valid[CALC_START] && !eof && c != '/') {
    if (!newline) { push_block(scanner, base + 1, INLINE_FLAG | CALC_FLAG); EMIT(CALC_START); }
    if (newline && (indent > base || (indent == base && line > 0 && c != 0xb7))) { push_block(scanner, indent, CALC_FLAG); EMIT(CALC_START); }
    /* Otherwise there are no steps yet, and the line is an item or the end of an enclosing block. */
  }
  /* What a block starts with can only be told after the comments. */
  if (valid[BLOCK_NUMBER] && is_digit_ascii(c)) return none;
  if (valid[BLOCK_START] && c == '/' && newline && !comment && indent > base) {
    if (scan_comment_line(lexer)) return LAYOUT_TOKEN;
    push_block(scanner, indent, 0);
    EMIT(BLOCK_START);
  }
  /* `initialize x : T ← e` */
  if (valid[BLOCK_START] && valid[NAME_START] && !newline && (is_id_first(c) || c == ID_BEGIN_ESCAPE)) {
    const uint32_t column = COLUMN();
    if (!word_read) look(lexer, word);
    while (lexer->lookahead == '.') { advance(lexer); look(lexer, word); }
    while (is_space(lexer->lookahead)) advance(lexer);
    if (lexer->lookahead == ':') {
      advance(lexer);
      if (lexer->lookahead != '=') EMIT(NAME_START);
    }
    push_block(scanner, column, INLINE_FLAG);
    EMIT(BLOCK_START);
  }
  if (valid[BLOCK_START] && !eof && c != '/' && strcmp(word, "else")) {
    const uint32_t column = COLUMN();
    /* A block at the top level can be in column 0 if it doesn't start like a command. */
    /* But in `· have : a := by⏎· simp`, the second line is the next item. */
    bool in_block = newline ? column > base || (column == base && line > 0 && !(c == 0xb7 && outer > line)) : !is_closer(c) && c != ',';
    if (!in_block && column == 0 && (is_id_first(c) || c == '(')) {
      if (c != '(' && !word_read) look(lexer, word);
      in_block = !has_underscore(word) && !is_header_word(word) && !is_continuation_word(word) && strcmp(word, "end");
    }
    if (in_block) {
      push_block(scanner, column, newline ? 0 : INLINE_FLAG);
      EMIT(BLOCK_START);
    }
    /* Otherwise the block is empty, and the line is an item or the end of an enclosing one. */
  }

  /* A type after the last field, like in `{ x := 1 : T }`, unless it is the type of the field: `{ x : T := 1 }` */
  if (c == ':' && block && fields && *array_get(&scanner->open, inner - 1) == bracket(K_BRACE) && valid[DEDENT] && !(find_mark(scanner, K_NAME) > inner)
      && !(find_mark(scanner, K_IF) > inner)) {
    advance(lexer);
    if (lexer->lookahead == '=' || lexer->lookahead == ':') return LAYOUT_STOP;
    char text[32];
    for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
      int32_t d = look(lexer, text);
      if (is_opener(d)) depth++;
      else if (closer_kind(d) && depth-- == 0) { POP(); EMIT(DEDENT); }
      else if (depth == 0 && d == ':' && lexer->lookahead == '=') break;
    }
    return LAYOUT_STOP;
  }

  /* `theorem x :⏎  if a then⏎    b⏎  else⏎    c := by simp` */
  bool in_let = find_mark(scanner, K_NAME) > inner || find_mark(scanner, K_PATTERN) > inner;
  for (uint32_t i = inner + 1; i < scanner->open.size; i++) in_let |= is_let(*array_get(&scanner->open, i)) && !is_done(*array_get(&scanner->open, i));
  /* `(by simp : T)` */
  uint32_t around = inner;
  while (around > 0 && (is_block(*array_get(&scanner->open, around)) || is_mark(*array_get(&scanner->open, around)))) around--;
  const uint16_t e = *array_get(&scanner->open, around);
  if (c == ':' && block && !fields && !in_let && !(find_mark(scanner, K_IF) > inner) && around > 0 && (e == bracket(K_PAREN) || e == bracket(K_BRACE)) && valid[DEDENT]
      && !in_head && !(find_mark(scanner, K_NAME) > inner) && !(find_mark(scanner, K_PATTERN) > inner) && !(find_mark(scanner, K_LIST) > inner)) {
    advance(lexer);
    if (lexer->lookahead == '=' || lexer->lookahead == ':' || !(space || newline || is_space(lexer->lookahead))) return LAYOUT_STOP;
    while (lexer->lookahead == ' ') advance(lexer);
    if (is_digit_ascii(lexer->lookahead)) { /* `(by ext : 2; simp)` */
      while (is_digit_ascii(lexer->lookahead)) advance(lexer);
      while (lexer->lookahead == ' ') advance(lexer);
      if (lexer->lookahead == ';' || lexer->lookahead == '\n' || lexer->lookahead == ')') return LAYOUT_STOP;
    }
    char text[32];
    for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
      int32_t d = look(lexer, text);
      if (is_opener(d)) depth++;
      else if (closer_kind(d) && depth-- == 0) { POP(); EMIT(DEDENT); }
      else if (depth == 0 && ((d == ':' && lexer->lookahead == '=') || (d == '=' && lexer->lookahead == '>') || d == 0x21a6)) break;
    }
    return LAYOUT_STOP;
  }
  if (c == ':' && block && ((entry & TERM_FLAG) || find_mark(scanner, K_SIGNATURE)) && !in_let && valid[DEDENT]) {
    advance(lexer);
    if (lexer->lookahead == '=') { POP(); EMIT(DEDENT); }
    return LAYOUT_STOP;
  }

  /* Closing brackets */
  const enum Kind kind = closer_kind(c);
  if (kind) {
    uint32_t i = find_open(scanner, kind);
    if (!i) return none;
    if (inner > i) { /* something is still open in the matching bracket */
      if (block ? !valid[DEDENT] : !valid[CLOSE]) return none;
      POP();
      EMIT(block ? DEDENT : UNCLOSED);
    }
    if (!valid[CLOSE]) return none;
    if (comment) return LAYOUT_STOP;
    scanner->open.size = inner + 1;
    close_bracket(scanner, lexer, c);
    if (c == '}') scanner->item = NO_RECOVERY;
    return LAYOUT_TOKEN;
  }
  if (c == NORM_BAR) {
    /* Lean parses norms as `atomic("‖" noWs) term noWs "‖"`: only an opening bar is directly followed by an operand. */
    uint32_t i = find_open(scanner, K_NORM);
    if (comment) return LAYOUT_STOP;
    advance(lexer);
    int32_t n = lexer->lookahead;
    if (valid[LNORM] && (is_id_first(n) || is_digit_ascii(n) || n == NORM_BAR || n == '(' || n == '[' || n == '{' || n == '-' || n == '@' || n == '$'
        || n == '.' || n == 0x27e8 || n == 0xb7 || n == 0x2191 || n == 0x21d1 || n == 0x222b || n == 0x2211 || n == 0x220f
        || n == 0x27ea || n == 0x221a || n == 0xab) && !(n == NORM_BAR && i && !space)) {
      open_bracket(scanner, lexer, K_NORM, LNORM);
      return LAYOUT_TOKEN;
    }
    if (!i) return LAYOUT_STOP;
    if (inner > i) {
      if (block ? !valid[DEDENT] : !valid[CLOSE]) return LAYOUT_STOP;
      POP();
      EMIT(block ? DEDENT : UNCLOSED);
    }
    if (!valid[CLOSE]) return LAYOUT_STOP;
    scanner->open.size = inner;
    if (n == SUBSCRIPT_PLUS || n == 0x2091) advance(lexer);
    lexer->mark_end(lexer);
    EMIT(CLOSE);
  }

  if (c == ';' && valid[LET_SEMICOLON]) {
    uint32_t i = scanner->open.size - 1;
    while (i > inner && !(is_let(*array_get(&scanner->open, i)) && !is_done(*array_get(&scanner->open, i))
        && column_of(*array_get(&scanner->open, i)) < MAX_COLUMN)) i--;
    if (i > inner) {
      advance(lexer);
      if (comment) return LAYOUT_STOP;
      scanner->open.size = i + 1;
      *array_get(&scanner->open, i) |= DONE_FLAG;
      EMIT_WORD(LET_SEMICOLON);
    }
  }
  if (!newline) {
    /* A `,` ends a block if it can belong to something around it. */
    if (c == ',' && block && !in_head && !fields && valid[DEDENT] && !(find_mark(scanner, K_LIST) > inner) && !(find_mark(scanner, K_TERMS) > inner) && !(find_mark(scanner, K_LOOP) > inner)) {
      /* In the pattern of an alternative, a `=>` follows. */
      const bool alternatives = find_alternatives(scanner, MAX_COLUMN) > inner;
      uint32_t i = inner;
      if (!(entry & INLINE_FLAG)) {
        while (i > 0 && (is_block(*array_get(&scanner->open, i)) ? !(*array_get(&scanner->open, i) & COMMA_FLAG)
          : is_mark(*array_get(&scanner->open, i)) && *array_get(&scanner->open, i) != bracket(K_REC))) i--;
      }
      if (i > 0) {
        if (alternatives) {
          char text[32];
          for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
            const int32_t d = look(lexer, text);
            if (is_opener(d)) depth++;
            else if (closer_kind(d) && depth-- == 0) break;
            else if (depth == 0 && ((d == '=' && lexer->lookahead == '>') || d == 0x21a6)) return LAYOUT_STOP;
            else if (depth == 0 && (d == 0x3bb || (d == ':' && lexer->lookahead == '=') || !strcmp(text, "fun") || !strcmp(text, "by")
                || !strcmp(text, "match") || !strcmp(text, "if") || !strcmp(text, "have") || !strcmp(text, "let") || !strcmp(text, "show"))) break;
          }
        }
        POP();
        while (is_alternatives(*array_back(&scanner->open))) array_pop(&scanner->open);
        EMIT(DEDENT);
      }
    }
    if (c == 'w' && block && valid[DEDENT]) {
      READ_WORD();
      if (!strcmp(word, "where")) { POP(); EMIT(DEDENT); }
    }
    /* `let x :=⏎    a;` in a term, a tactic block, or a `do`, and `obtain x :=⏎    a, b` */
    if ((c == ';' || (c == ',' && inner == scanner->open.size - 1)) && block && (entry & TERM_FLAG) && valid[DEDENT] && !in_let) {
      uint32_t i = inner - 1;
      while (i > 0 && (is_mark(*array_get(&scanner->open, i)) || (*array_get(&scanner->open, i) & TERM_FLAG))) i--;
      if (c == ';' ? i > 0 || enclosing_let(scanner, inner) : i > 0 && is_block(*array_get(&scanner->open, i))) { POP(); EMIT(DEDENT); }
    }
    goto opening;
  }
  if (valid[ITEMS_START] && !valid[INDENT] && indent == 0 && newline && line == 0 && (c == '(' || is_id_first(c))) {
    bool field = c == '(';
    if (!field) {
      if (!word_read) look(lexer, word);
      while (lexer->lookahead == ' ') advance(lexer);
      field = lexer->lookahead == ':';
    }
    if (field) { push_block(scanner, 0, ITEMS_FLAG); EMIT(ITEMS_START); }
    return LAYOUT_STOP;
  }
  if ((valid[INDENT] || valid[ITEMS_START]) && indent > base && c != '|') {
    bool items = !valid[INDENT];
    /* The value of a `←` can go on in its column, unless it is a list: `let x ←⏎  let some y := z | w⏎  y` */
    if (items && valid[LNORM]) {
      if (c == 'l') READ_WORD();
      items = !strcmp(word, "let");
    }
    push_block(scanner, indent, items ? ITEMS_FLAG : TERM_FLAG);
    EMIT(valid[INDENT] ? INDENT : ITEMS_START);
  }
  const bool first_step = (entry & CALC_FLAG) && (entry & INLINE_FLAG);
  if (block && (entry & CALC_FLAG) && c == '_' && valid[NEWLINE] && (first_step ? indent >= top : indent > top)) {
    advance(lexer);
    if (lexer->lookahead != ' ') return LAYOUT_STOP;
    if (first_step) {
      POP();
      push_block(scanner, indent, CALC_FLAG);
    }
    scanner->item = item;
    EMIT(NEWLINE);
  }
  if (block) {
    /* The steps of a `calc` may be indented less than its first step. */
    if ((entry & CALC_FLAG) && c == '_' && valid[NEWLINE] && valid[DEDENT] && indent < top) {
      uint32_t o = inner - 1;
      while (!is_block(*array_get(&scanner->open, o))) o--;
      if (indent >= column_of(*array_get(&scanner->open, o))) {
        advance(lexer);
        if (lexer->lookahead == ' ') {
          POP();
          push_block(scanner, indent, CALC_FLAG);
          scanner->item = item;
          EMIT(NEWLINE);
        }
        POP();
        EMIT(DEDENT);
      }
    }
    if (goes_on) return none;
    if (valid[DEDENT] && indent < top && !fields) {
      /* An operator continues a term in any column. */
      if (!(entry & ITEMS_FLAG) && indent > 0) {
        if (c == '<' || c == '|') {
          advance(lexer);
          const int32_t n = lexer->lookahead;
          if (c == '<' ? n != '-' : n == '|' || n == '>') return LAYOUT_STOP;
        } else if (is_infix_start(c) && c != ':' && c != ',' && c != '=') return none;
      }
      POP();
      /* A term that ends in a block can't be continued by an argument, so the next line is the rest of the `let`. */
      const uint32_t mark = !(entry & TERM_FLAG) ? enclosing_let(scanner, inner) : 0;
      if (mark && c != '|' && find_alternatives(scanner, MAX_COLUMN) < mark) {
        *array_get(&scanner->open, mark) = (*array_get(&scanner->open, mark) & ~MAX_COLUMN) | (indent < MAX_COLUMN ? indent : MAX_COLUMN - 1);
      }
      EMIT(DEDENT);
    }
  }
  /* `{ x :=⏎  a⏎  y := b }` */
  if (block && (entry & TERM_FLAG) && inner == scanner->open.size - 1 && indent == top && newline && valid[DEDENT] && !is_infix_start(c) && c != '<' && c != '/' && is_block(*array_get(&scanner->open, inner - 1))
      && (*array_get(&scanner->open, inner - 1) & FIELDS_FLAGS) && column_of(*array_get(&scanner->open, inner - 1)) >= indent) {
    char text[32];
    if (is_id_first(c) || c == ID_BEGIN_ESCAPE) {
      static const char *const words[] = {"let", "letI", "have", "haveI", "if", "match", "show", "suffices", "fun", "by", "do", "open", NULL};
      look(lexer, text);
      bool field = !is_one_of(text, words), value = false;
      for (int n = 0, depth = 0; field && n < MAX_LOOKAHEAD && !lexer->eof(lexer) && lexer->lookahead != '\n'; n++) {
        const int32_t d = look(lexer, text);
        if (is_opener(d)) depth++;
        else if (closer_kind(d) && depth-- == 0) break;
        else if (depth == 0 && d == ':' && lexer->lookahead == '=') { value = true; break; }
      }
      if (field && value) { POP(); EMIT(DEDENT); }
      return LAYOUT_STOP;
    }
    return none;
  }
  /* `let x :=⏎{ y := 1 }⏎z` */
  if (block && (entry & TERM_FLAG) && indent == top && valid[DEDENT] && !is_infix_start(c) && c != '<' && c != '/') {
    const uint32_t mark = enclosing_let(scanner, inner);
    if (mark && column_of(*array_get(&scanner->open, mark)) >= indent) {
      if (c >= 'a' && c <= 'z') READ_WORD();
      if (!is_continuation_word(word)) { POP(); EMIT(DEDENT); }
      return none;
    }
  }
  /* `let x ←⏎    y⏎    let z := w` */
  if (block && (entry & TERM_FLAG) && inner == scanner->open.size - 1 && indent == top && (c == 'l' || c == 'i' || c == 'h' || c == 'r')) {
    READ_WORD();
    uint32_t i = inner - 1;
    while (i > 0 && !is_block(*array_get(&scanner->open, i))) i--;
    const uint16_t e = *array_get(&scanner->open, i);
    const bool item = i > 0 && !(e & FIELDS_FLAGS) && (!strcmp(word, "let") || !strcmp(word, "if") || !strcmp(word, "have") || !strcmp(word, "return"));
    /* `let x ←⏎    f fun a =>⏎    g⏎    let y := z` */
    if (item && (e & TERM_FLAG) && column_of(e) == top && valid[DEDENT]) { POP(); EMIT(DEDENT); }
    if (item && !(e & TERM_FLAG) && valid[NEWLINE]) {
      *array_get(&scanner->open, inner) = (entry & ~TERM_FLAG) | ITEMS_FLAG;
      NEXT_ITEM();
    }
  }
  /* `deriving` after the fields of `structure A where⏎  mk ::⏎    x : Nat` */
  if (block && (entry & ITEMS_FLAG) && indent >= top && valid[DEDENT] && !valid[NEWLINE] && c == 'd') {
    READ_WORD();
    if (!strcmp(word, "deriving")) { POP(); EMIT(DEDENT); }
  }
  uint32_t let = scanner->open.size - 1;

  /* The body doesn't have to be in the same column if it starts with something that isn't an argument. */
  if (valid[NEWLINE] && !(block && indent == top) && (c == 'i' || c == 'l' || c == 'h' || c == 'm' || c == 's' || c == 'r')) {
    static const char *const words[] = {"if", "let", "letI", "have", "haveI", "match", "show", "suffices", NULL};
    READ_WORD();
    /* In Lean, the items of a block don't have to be in the same column, so accept those that can't continue the last one. */
    if (block && !(entry & (TERM_FLAG | FIELDS_FLAGS)) && indent > top && !first_step && (!strcmp(word, "let") || !strcmp(word, "if") || !strcmp(word, "have") || !strcmp(word, "return"))) NEXT_ITEM();
    if (is_one_of(word, words)) while (let > inner && !is_let(*array_get(&scanner->open, let))) let--;
    else let = inner;
    if (let > inner) { scanner->open.size = let; scanner->item = item; EMIT(NEWLINE); }
    let = scanner->open.size - 1;
  }
  while (let > inner && !is_block(*array_get(&scanner->open, let))
      && !(is_let(*array_get(&scanner->open, let)) && (column_of(*array_get(&scanner->open, let)) == indent
          || (column_of(*array_get(&scanner->open, let)) > indent && !is_done(*array_get(&scanner->open, let)) && *array_get(&scanner->open, let - 1) != bracket(K_IF))))) let--;
  if (is_block(*array_get(&scanner->open, let))) let = inner;
  if (block || let > inner) {
    if (valid[NEWLINE] && (let > inner || (indent == top && !first_step))) {
      if (is_infix_start(c)) return none;
      if (c == '/' && !comment && scan_comment_line(lexer)) return LAYOUT_TOKEN;
      if (c == '<') {
        advance(lexer);
        if (lexer->lookahead == '-') NEXT_ITEM();
        return LAYOUT_STOP;
      }
      if (c >= 'a' && c <= 'z') {
        READ_WORD();
        /* `where` can be in the column of the block before it, but isn't a part of it. */
        if (block && valid[DEDENT] && is_declaration_word(word) && !(entry & (ITEMS_FLAG | TERM_FLAG))) { POP(); EMIT(DEDENT); }
        const bool hint = !strncmp(word, "termination_by", 14) || !strcmp(word, "decreasing_by") || is_fixpoint_word(word);
        if (block && valid[DEDENT] && (!strcmp(word, "where") || !strcmp(word, "deriving")
            || (hint && !(entry & ITEMS_FLAG) && !(find_mark(scanner, K_REC) > inner)))) { POP(); EMIT(DEDENT); }
        if (is_continuation_word(word) && !(let > inner && !strcmp(word, "do"))) return LAYOUT_STOP;
      }
      if (let > inner) { scanner->open.size = let; scanner->item = item; EMIT(NEWLINE); }
      if (entry & TERM_FLAG) goto opening; /* the term continues */
      /* `exact⏎{ x := y }` */
      if (valid[ARGUMENT_EXPECTED] && (c == 0x27e8 || c == '{')) goto opening;
      NEXT_ITEM();
    }
  }
opening:

  if (c == '.' && (valid[DOT] || valid[INACCESSIBLE_OPEN])) {
    advance(lexer);
    if (lexer->lookahead == '(' && valid[INACCESSIBLE_OPEN] && !comment) {
      advance(lexer);
      lexer->mark_end(lexer);
      array_push(&scanner->open, bracket(K_PAREN));
      EMIT(INACCESSIBLE_OPEN);
    }
    if (!valid[DOT]) return LAYOUT_STOP;
    if (comment || (lexer->lookahead != ' ' && lexer->lookahead != ')' && lexer->lookahead != ']' && lexer->lookahead != ',')) return LAYOUT_STOP;
    lexer->mark_end(lexer);
    EMIT(DOT);
  }
  /* `by decide <| x`. Other tactics can have an argument that goes on with a `<|`. */
  if (c == '<' && valid[TACTIC_NAME] && block && (entry & INLINE_FLAG) && valid[DEDENT]) {
    advance(lexer);
    if (lexer->lookahead != '|') return LAYOUT_STOP;
    advance(lexer);
    if (lexer->lookahead == '>') return LAYOUT_STOP;
    POP();
    EMIT(DEDENT);
  }
  if (c == '+' && entry == bracket(K_NEG_SUCC) && valid[NEG_SUCC_CLOSE]) {
    advance(lexer);
    while (is_space(lexer->lookahead)) advance(lexer);
    if (lexer->lookahead != '1') return LAYOUT_STOP;
    advance(lexer);
    if (lexer->lookahead != ']') return LAYOUT_STOP;
    advance(lexer);
    if (comment) return LAYOUT_STOP;
    lexer->mark_end(lexer);
    POP();
    EMIT(NEG_SUCC_CLOSE);
  }
  if (minus && lexer->lookahead == '[' && valid[NEG_SUCC_OPEN]) {
    /* `-[n+1]` */
    int32_t before = 0, last = 0;
    char text[32];
    advance(lexer);
    if (comment) return LAYOUT_STOP;
    lexer->mark_end(lexer);
    for (int n = 0, depth = 0; n < MAX_LOOKAHEAD && !lexer->eof(lexer); n++) {
      const int32_t d = lexer->lookahead;
      look(lexer, text);
      if (is_opener(d)) depth++;
      else if (closer_kind(d) && depth-- == 0) {
        if (before != '+' || last != '1') break;
        array_push(&scanner->open, bracket(K_NEG_SUCC));
        EMIT(NEG_SUCC_OPEN);
      }
      if (!is_space(d)) { before = last; last = d; }
    }
    return LAYOUT_STOP;
  }
  if (c == '%' && valid[PERCENT] && !space && !newline) {
    advance(lexer);
    if (!is_space(lexer->lookahead) && !is_closer(lexer->lookahead) && lexer->lookahead != ',') return LAYOUT_STOP;
    lexer->mark_end(lexer);
    EMIT(PERCENT);
  }
  if (valid[MESSAGE_START] && c != '%') {
    char first[32];
    const int32_t d = look(lexer, first);
    if (is_opener(d)) skip_to_close(lexer);
    while (!lexer->eof(lexer) && !is_space(lexer->lookahead)) advance(lexer);
    while (is_space(lexer->lookahead)) advance(lexer);
    if (lexer->lookahead == '"') array_push(&scanner->open, bracket(K_MESSAGE));
    EMIT(MESSAGE_START);
  }
  if (c == '"' && valid[INTERPOLATION_QUOTE] && (valid[MESSAGE_EXPECTED] || *array_back(&scanner->open) == bracket(K_MESSAGE))) {
    if (!valid[MESSAGE_EXPECTED]) scanner->open.size--;
    advance(lexer);
    if (comment) return LAYOUT_STOP;
    lexer->mark_end(lexer);
    while (!lexer->eof(lexer) && lexer->lookahead != '"') {
      if (lexer->lookahead == '{') EMIT(INTERPOLATION_QUOTE);
      if (lexer->lookahead == '\\') advance(lexer);
      advance(lexer);
    }
    return LAYOUT_STOP;
  }
  if (valid[LET_START] && (c == 'l' || c == 'h' || c == 's' || c == 'a' || c == 'd')) {
    static const char *const words[] = {"let", "letI", "let'", "let_fun", "let_delayed", "let_expr", "have", "haveI", "have'", "suffices",
      "assert!", "debug_assert!", "dbg_trace", NULL};
    READ_WORD();
    if (is_one_of(word, words) && lexer->lookahead != '.') {
      const uint32_t column = COLUMN();
      push_mark(scanner, column, LET_FLAG);
      EMIT(LET_START);
    }
  }
  /* The index of an operator, if an operand follows: `M →ₗ[R] N`, but not `xs ++[x]` */
  if (!space && !newline && ((c == '[' && valid[OP_LBRACKET]) || (c == 0x2045 && valid[OP_LLIE]))) {
    advance(lexer);
    lexer->mark_end(lexer);
    if (skip_to_close(lexer) && lexer->lookahead == ' ') {
      while (lexer->lookahead == ' ') advance(lexer);
      const int32_t n = lexer->lookahead;
      if (is_id_first(n) || is_opener(n) || is_digit_ascii(n) || n == ID_BEGIN_ESCAPE || n == '_' || n == '$' || n == '\n' || !is_infix_start(n)) {
        array_push(&scanner->open, bracket(c == '[' ? K_BRACKET : K_LIE));
        EMIT(c == '[' ? OP_LBRACKET : OP_LLIE);
      }
    }
    return LAYOUT_STOP;
  }
  /* Opening brackets */
  if (none == LAYOUT_NONE) {
    static const struct { int32_t c; uint8_t kind, token; } brackets[] = {
      {'(', K_PAREN, LPAREN}, {'[', K_BRACKET, LBRACKET}, {0x27e8, K_ANGLE, LANGLE}, {0x2039, K_GUILLEMET, LGUILLEMET},
      {0x27e6, K_QUOTIENT, LQUOTIENT},
      {0x230a, K_FLOOR, LFLOOR}, {0x2308, K_CEIL, LCEIL}, {0x2045, K_LIE, LLIE}, {0x27ea, K_INNER, LINNER}, {0x231c, K_CORNER, LCORNER}, {0x2983, K_STRICT, LSTRICT}};
    for (unsigned i = 0; i < sizeof brackets / sizeof *brackets; i++) if (c == brackets[i].c) {
      enum TokenType t = brackets[i].token;
      if (c == '(' && valid[IMMEDIATE_LPAREN] && !space) t = IMMEDIATE_LPAREN;
      if (c == '[' && valid[IMMEDIATE_LBRACKET] && !space) t = IMMEDIATE_LBRACKET;
      advance(lexer);
      lexer->mark_end(lexer);
      if (t == IMMEDIATE_LPAREN && valid[QUOTED_LPAREN] && (is_space(lexer->lookahead) || lexer->lookahead == '$' || lexer->lookahead == '@' || is_id_first(lexer->lookahead))) {
        const enum QuotationKind q = quotation_kind(lexer);
        array_push(&scanner->open, bracket(q == Q_COMMANDS ? K_QUOTATION : K_PAREN));
        EMIT(q == Q_TOKENS ? QUOTED_LPAREN : IMMEDIATE_LPAREN);
      }

      if (t == IMMEDIATE_LPAREN && valid[QUOTED_LPAREN] && lexer->lookahead == '#') {
        array_push(&scanner->open, bracket(K_PAREN));
        advance(lexer);
        EMIT(lexer->lookahead >= 'a' && lexer->lookahead <= 'z' ? QUOTED_LPAREN : IMMEDIATE_LPAREN);
      }

      if (t == LPAREN && valid[CONFIG_LPAREN] && at_config(lexer)) {
        array_push(&scanner->open, bracket(K_PAREN));
        EMIT(CONFIG_LPAREN);
      }
      char name[32] = {0};
      if (t == LPAREN && valid[TACTIC_LPAREN] && valid[LPAREN] && !binders && (lexer->lookahead == 'd' || lexer->lookahead == 'n')) {
        scan_word(lexer, name);
        if (is_tactic_config_word(name)) {
          array_push(&scanner->open, bracket(K_PAREN));
          EMIT(tactic_config_kind(lexer, name, valid[BINDER_LPAREN] && !valid[DEDENT], !valid[NO_ARROW]));
        }
      }
      if (c == '(' && t == LPAREN && valid[BINDER_LPAREN] && (!valid[LPAREN] || ((binders || !valid[DEDENT]) && at_binder(lexer, name, binders, !valid[NO_ARROW])))) t = BINDER_LPAREN;
      if (c == '[' && t == LBRACKET && valid[BINDER_LBRACKET]
          && (!valid[LBRACKET] || binders
              || (lexer->lookahead >= 'A' && lexer->lookahead <= 'Z' && !has_comma(lexer) && at_arrow(lexer, true)))) t = BINDER_LBRACKET;
      if (c == 0x2983 && valid[TRIPLE_OPEN] && (!valid[LSTRICT] || (valid[LPAREN] && !binders && !at_binder(lexer, name, false, true)))) t = TRIPLE_OPEN;
      if (!valid[t]) return LAYOUT_STOP;
      array_push(&scanner->open, bracket(brackets[i].kind));
      EMIT(t);
    }
    if (c == '{' && (valid[LBRACE] || valid[LBRACES] || valid[BINDER_LBRACE])) {
      advance(lexer);
      lexer->mark_end(lexer);
      if (valid[DO_LBRACE]) {
        *array_get(&scanner->open, inner) |= BRACED_FLAGS;
        array_push(&scanner->open, bracket(K_BRACE));
        EMIT(DO_LBRACE);
      }
      char name[32] = {0};
      if (valid[LBRACES] && lexer->lookahead == '{') {
        advance(lexer);
        lexer->mark_end(lexer);
        if (!valid[LBRACE] || binders || at_binder(lexer, name, true, true)) { array_push(&scanner->open, bracket(K_BRACES)); EMIT(LBRACES); }
        return LAYOUT_STOP;
      }
      enum TokenType t = valid[LBRACE] ? brace_kind(lexer, binders) : BINDER_LBRACE;
      if (!valid[t]) t = LBRACE;
      if (!valid[t]) return LAYOUT_STOP;
      array_push(&scanner->open, bracket(K_BRACE));
      EMIT(t);
    }
  }
#undef COLUMN
#undef READ_WORD
#undef EMIT_WORD
#undef EMIT
#undef POP
#undef NEXT_ITEM
#undef CLOSE_ONE
  return none;
}

/* Read an antiquotation that stands for a name: `$x:ident`, `$(f x)?`, `$[$x],*`. */
static bool scan_name_antiquotation(TSLexer *lexer) {
  while (lexer->lookahead == '$') advance(lexer);
  if (lexer->lookahead == '(' || lexer->lookahead == '[') {
    advance(lexer);
    if (!skip_to_close(lexer)) return false;
  } else {
    if (!is_id_first(lexer->lookahead)) return false;
    while (is_id_rest(lexer->lookahead)) advance(lexer);
  }
  lexer->mark_end(lexer);
  if (lexer->lookahead == ':') {
    advance(lexer);
    if (is_id_first(lexer->lookahead)) {
      while (is_id_rest(lexer->lookahead) || lexer->lookahead == '.') advance(lexer);
      lexer->mark_end(lexer);
    }
  }
  const int32_t c = lexer->lookahead;
  if (c == ',' || c == '|' || c == ';') {
    advance(lexer);
    if (lexer->lookahead == '*' || lexer->lookahead == '+') { advance(lexer); lexer->mark_end(lexer); }
  } else if (c == '*' || c == '?' || c == '+') {
    advance(lexer);
    lexer->mark_end(lexer);
  }
  lexer->result_symbol = NAME_ANTIQUOT;
  return true;
}

/* ---------- error recovery ------------------------------------------------ */

/*
 * All tokens are valid here, so look for something from which the parser can
 * go on: a closing bracket, the next item of an open block, or a command. The
 * parser then returns to the last state in which the token is valid, if that
 * isn't too far back. If it can't return to the top level, the command is
 * skipped as a whole. Otherwise tree-sitter might prefer to skip only its
 * keyword and to read the rest as a part of what is still open.
 *
 * tree-sitter ignores empty tokens during recovery, unless they change the
 * state of the scanner or come after some whitespace.
 */
static bool scan_recovery(struct Scanner *scanner, TSLexer *lexer) {
  bool newline = false;
  const uint16_t item = line_end(lexer);
  lexer->mark_end(lexer);
  if (lexer->get_column(lexer) == 0 && at_command(lexer)) {
    /* tree-sitter doesn't go back while another version of the parse looks better, for example one with a
       missing bracket. That version may have failed by now, so try it once more. */
    if (scanner->item != RETRIED) {
      scanner->item = RETRIED;
      lexer->result_symbol = ABANDONED_COMMAND;
      return true;
    }
    scanner->item = 0;
    for (unsigned lines = 0; !lexer->eof(lexer) && lines < 100000;) {
      if (lexer->lookahead != '\n') { advance(lexer); continue; }
      lexer->mark_end(lexer);
      advance(lexer);
      lines++;
      int32_t c = lexer->lookahead;
      if (is_id_first(c) || c == '@' || c == '#' || c == '/' || c == '-') break;
    }
    if (lexer->eof(lexer)) lexer->mark_end(lexer);
    lexer->result_symbol = ERROR_SENTINEL;
    return true;
  }
  while (lexer->lookahead == ' ' || lexer->lookahead == '\t' || lexer->lookahead == '\r' || lexer->lookahead == '\n') {
    newline |= lexer->lookahead == '\n';
    skip(lexer);
  }
  const enum Kind kind = closer_kind(lexer->lookahead);
  const uint32_t open = kind ? find_open(scanner, kind) : 0;
  if (open) { scanner->open.size = open + 1; return close_bracket(scanner, lexer, lexer->lookahead); }
  const int32_t o = lexer->lookahead;
  if (o == '(' || o == '[' || o == '{' || o == 0x27e8) {
    advance(lexer);
    return open_bracket(scanner, lexer, o == '(' ? K_PAREN : o == '[' ? K_BRACKET : o == '{' ? K_BRACE : K_ANGLE,
                        o == '(' ? LPAREN : o == '[' ? LBRACKET : o == '{' ? LBRACE : LANGLE);
  }
  if (newline || lexer->eof(lexer)) {
    lexer->result_symbol = ABANDONED_ITEM;
    if (item != scanner->item && abandon(scanner, lexer->eof(lexer) ? 0 : lexer->get_column(lexer))) return true;
  }
  if (!newline || lexer->eof(lexer) || lexer->get_column(lexer) != 0) return false;
  lexer->mark_end(lexer);
  if (!at_command(lexer)) return false;
  array_clear(&scanner->open);
  array_push(&scanner->open, 0);
  scanner->item = 0;
  lexer->result_symbol = ABANDONED_COMMAND;
  return true;
}

/* ---------- dispatch ----------------------------------------------------- */

static bool scan(struct Scanner *scanner, TSLexer *lexer,
                 const bool *valid_symbols) {
  /* All tokens are valid during error recovery. */
  if (valid_symbols[ERROR_SENTINEL]) return scan_recovery(scanner, lexer);

  /*
   * After a `:` or `:=`, the grammar allows that there is no term, so that unfinished code isn't an error. But if there
   * is anything that can be a term, it is one, so hide the tokens that could end the declaration instead. (The scanner
   * returns those before the next command and at the end of the file even if they aren't valid.)
   */
  bool valid[ERROR_SENTINEL + 1];
  const bool *closing = valid_symbols;
  if (valid_symbols[TERM_EXPECTED]) {
    static const uint8_t ends[] = {CLOSE, UNCLOSED, BINDERS_END, INTERPOLATION_QUOTE, NEG_SUCC_CLOSE, NEWLINE, DEDENT, ALTERNATIVES_END,
      COMMAND_START, END_OF_FILE, ELSE, ELSE_IF, LOOP_DO, ELSE_BAR, SPECIFICATION_NAME, GIVEN};
    memcpy(valid, valid_symbols, sizeof valid);
    for (unsigned i = 0; i < sizeof ends; i++) valid[ends[i]] = false;
    valid_symbols = valid;
  }

  enum LayoutResult r = scan_layout(scanner, lexer, valid_symbols, closing);
  if (r == LAYOUT_TOKEN) return true;
  if (r == LAYOUT_STOP) return false;
  if (r == LAYOUT_COMMENT) return scan_comment(scanner, lexer, valid_symbols);
  if (r == LAYOUT_RAW_STRING) return valid_symbols[RAW_STRING_LITERAL] && scan_raw_string_after_r(lexer);
  if (r == LAYOUT_WORD || r == LAYOUT_UNICODE_WORD) {
    return valid_symbols[SCANNED_IDENT] && scan_identifier_continue(lexer, r == LAYOUT_UNICODE_WORD);
  }

  /* Skip plain whitespace so the rest of the scanner's view matches
     the lexer's. */
  while (lexer->lookahead == ' '
      || lexer->lookahead == '\t'
      || lexer->lookahead == '\r'
      || lexer->lookahead == '\n') {
    skip(lexer);
  }

  if ((valid_symbols[BLOCK_COMMENT]
    || valid_symbols[DOC_COMMENT]
    || valid_symbols[MODULE_DOC_COMMENT])
      && lexer->lookahead == '/') {
    advance(lexer);
    if (lexer->lookahead != '-') return false;
    advance(lexer);
    return scan_comment(scanner, lexer, valid_symbols);
  }

  if (lexer->lookahead == '$' && valid_symbols[NAME_ANTIQUOT]) {
    if (!scan_name_antiquotation(lexer)) return false;
    /* Only terms can start with a norm, but not patterns. */
    if (!valid_symbols[LNORM] || valid_symbols[TERM_TACTIC] || valid_symbols[ALTERNATIVES_START]) return true;
    /* `if $h : $c then` */
    while (lexer->lookahead == ' ') advance(lexer);
    if (lexer->lookahead != ':') return false;
    advance(lexer);
    return lexer->lookahead == ' ';
  }

  /* `r` may start either a raw string or an identifier. */
  if (lexer->lookahead == 'r'
      && (valid_symbols[RAW_STRING_LITERAL] || valid_symbols[SCANNED_IDENT])) {
    advance(lexer);
    int32_t next = lexer->lookahead;
    if (valid_symbols[RAW_STRING_LITERAL]
        && (next == '"' || next == '#')) {
      return scan_raw_string_after_r(lexer);
    }
    if (valid_symbols[SCANNED_IDENT]) {
      return scan_identifier_continue(lexer, false);
    }
    return false;
  }

  if (valid_symbols[SCANNED_IDENT]
      && (lexer->lookahead == ID_BEGIN_ESCAPE
       || is_id_first(lexer->lookahead))) {
    if (scan_identifier(lexer)) return true;
  }

  return false;
}

/* ---------- tree-sitter ABI --------------------------------------------- */

void *tree_sitter_lean_external_scanner_create(void) {
  struct Scanner *s = ts_calloc(1, sizeof(struct Scanner));
  array_init(&s->open);
  array_push(&s->open, 0);
  return s;
}

void tree_sitter_lean_external_scanner_destroy(void *payload) {
  struct Scanner *s = payload;
  array_delete(&s->open);
  ts_free(s);
}

unsigned tree_sitter_lean_external_scanner_serialize(void *payload, char *buffer) {
  struct Scanner *s = payload;
  const uint16_t head[] = {s->item, s->comment};
  unsigned offset = sizeof head;
  memcpy(buffer, head, sizeof head);
  for (uint32_t i = 0;
       i < s->open.size && offset + sizeof(uint16_t) <= TREE_SITTER_SERIALIZATION_BUFFER_SIZE;
       i++) {
    uint16_t v = *array_get(&s->open, i);
    memcpy(buffer + offset, &v, sizeof v);
    offset += sizeof v;
  }
  return offset;
}

void tree_sitter_lean_external_scanner_deserialize(void *payload,
                                                   const char *buffer,
                                                   unsigned length) {
  struct Scanner *s = payload;
  array_clear(&s->open);
  uint16_t head[] = {0, 0};
  unsigned offset = sizeof head;
  if (length >= offset) memcpy(head, buffer, sizeof head);
  s->item = head[0];
  s->comment = head[1];
  while (offset + sizeof(uint16_t) <= length) {
    uint16_t v;
    memcpy(&v, buffer + offset, sizeof v);
    array_push(&s->open, v);
    offset += sizeof v;
  }
  if (s->open.size == 0) array_push(&s->open, 0);
}

bool tree_sitter_lean_external_scanner_scan(void *payload, TSLexer *lexer,
                                            const bool *valid_symbols) {
  return scan((struct Scanner *)payload, lexer, valid_symbols);
}
