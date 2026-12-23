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
  SCANNED_IDENT, BLOCK_COMMENT, DOC_COMMENT, MODULE_DOC_COMMENT, RAW_STRING_LITERAL,
  LPAREN, LBRACKET, LBRACE, LBRACES, LSTRICT, LANGLE, LGUILLEMET, LQUOTIENT,
  LFLOOR, LCEIL, LLIE, LINNER, LNORM,
  IMMEDIATE_LPAREN, IMMEDIATE_LBRACKET,
  CLOSE,
  INDENT, DEDENT, NEWLINE, BLOCK_START, FIELDS_START, BRACE_START, COMMAND_START, END_OF_FILE,
  IN_PAREN, IN_BRACKET, IN_BRACE, HEAD_START, HEAD_END, COMMAND_EXPECTED,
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
};
#define RETRIED UINT16_MAX /* in `item`, see `scan_recovery` */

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
static bool scan_comment(TSLexer *lexer, const bool *valid_symbols) {
  int kind;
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
  lexer->result_symbol = kind;
  return true;
}

/* ---------- raw strings -------------------------------------------------- */

/*
 * Recognize r"…", r#"…"#, r##"…"##, … with matching `#` counts. The
 * leading `r` is assumed already consumed by the dispatcher.
 */
static bool scan_raw_string_after_r(TSLexer *lexer) {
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
      if (seen == hashes) {
        lexer->mark_end(lexer);
        lexer->result_symbol = RAW_STRING_LITERAL;
        return true;
      }
    } else {
      advance(lexer);
    }
  }
}

/* Read an identifier component, as far as it fits. Returns whether it is plain ASCII. */
static bool scan_word(TSLexer *lexer, char word[32]) {
  unsigned n = 0;
  bool ascii = true;
  while (is_id_rest(lexer->lookahead)) {
    if (n < 31) word[n] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
    ascii &= lexer->lookahead < 0x80;
    n++;
    advance(lexer);
  }
  word[n < 31 ? n : 31] = 0;
  return ascii;
}

/*
 * After `set`: does a `:=` follow outside of brackets? It has to be on the
 * same line unless there is a type, which can take several lines.
 */
static bool at_binding(TSLexer *lexer) {
  int depth = 0;
  bool type = false;
  for (int n = 0; n < 1000 && !lexer->eof(lexer); n++) {
    int32_t c = lexer->lookahead;
    advance(lexer);
    if (c == '(' || c == '{' || c == '[' || c == 0x27e8) depth++;
    else if (c == ')' || c == '}' || c == ']' || c == 0x27e9) { if (--depth < 0) return false; }
    else if (depth > 0) continue;
    else if (c == ':') { if (lexer->lookahead == '=') return true; type = true; }
    else if (c == ';' || (c == '\n' && !type)) return false;
  }
  return false;
}

/* ---------- commands ----------------------------------------------------- */

static bool is_command_word(const char *w) {
  static const char *const words[] = {
    "abbrev", "add_decl_doc", "alias", "assert_not_exists", "assert_not_imported", "attribute", "axiom",
    "builtin_initialize", "class", "coinductive", "constant", "declare_syntax_cat", "def", "elab", "elab_rules",
    "end", "example", "export", "include", "inductive", "infix", "infixl", "infixr", "initialize",
    "initialize_simps_projections", "instance", "lemma", "library_note", "local", "macro", "macro_rules",
    "meta", "mutual", "namespace", "noncomputable", "nonrec", "notation", "notation3", "omit", "opaque", "open",
    "partial", "postfix", "prefix", "private", "protected", "public", "register_builtin_option",
    "register_option", "scoped", "section", "set_option", "structure", "syntax", "theorem", "unif_hint",
    "universe", "universes", "unsafe", "variable", "grind_pattern", "assert_exists", "check_assertions",
    "register_error_explanation", "recommended_spelling", "to_dual_insert_cast", "to_dual_insert_cast_fun", NULL};
  for (int i = 0; words[i]; i++) if (!strcmp(w, words[i])) return true;
  return false;
}

/* ---------- open blocks and brackets ------------------------------------- */

/*
 * An entry is a block, with the column of its items, or a bracket. The grammar
 * accepts the same tokens after every term, so only the scanner knows what can
 * end or separate something.
 */
#define COMMA_FLAG     0x8000 /* a block that a `,` doesn't end: a list of fields, or one that starts on a new line */
#define BRACKET_FLAG   0x4000 /* a bracket; the lower bits are its kind */
#define ABANDONED_FLAG 0x2000 /* a block whose current item has been abandoned */
#define MAX_COLUMN     0x1fff

enum Kind {
  K_PAREN = 1, K_BRACKET, K_BRACE, K_BRACES, K_ANGLE, K_GUILLEMET, K_QUOTIENT, K_FLOOR, K_CEIL, K_LIE, K_INNER,
  K_STRICT, K_NORM,
  K_HEAD, /* not a bracket, but the head of a quantifier or `match`: a `,` in it doesn't end a block */
};

static inline bool is_block(uint16_t e) { return !(e & BRACKET_FLAG); }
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
    case 0x2984: return K_STRICT;
    default: return 0;
  }
}

/* Lean closes `{{` with `}}`. */
static bool matches(uint16_t e, enum Kind k) {
  return e == bracket(k) || (k == K_BRACE && e == bracket(K_BRACES));
}

/* The index of the innermost open bracket of this kind, or 0. */
static uint32_t find_open(struct Scanner *s, enum Kind k) {
  for (uint32_t i = s->open.size - 1; i > 0; i--) if (matches(*array_get(&s->open, i), k)) return i;
  return 0;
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

enum LayoutResult {
  LAYOUT_NONE,   /* no token; only whitespace was consumed */
  LAYOUT_TOKEN,
  LAYOUT_WORD,   /* no token, but the lexer has consumed the start of an identifier */
  LAYOUT_UNICODE_WORD, /* the same, and it isn't plain ASCII */
  LAYOUT_COMMENT, /* no token, but the lexer has consumed a `/-` */
  LAYOUT_STOP,   /* no token, but the lexer has moved past more than whitespace */
};

static bool is_closer(int32_t c) { return closer_kind(c) != 0; }

/* Characters that can only continue an expression, never start an item. */
static bool is_infix_start(int32_t c) {
  if (c == '|' || c == '=' || c == '>' || c == '+' || c == ',' || c == ':' || c == '^' || c == '%' || c == '\\') return true;
  if (c == 0xd7 /* × */) return true;
  if (c == 0x2190 /* ← */ || c == 0x2191 || c == 0x2193 || c == 0x21a5 || c == 0x21d1) return false;
  if (c >= 0x2192 && c <= 0x21ff) return true;
  if (c == 0x2200 || c == 0x2202 || c == 0x2203 || c == 0x2205 || c == 0x220f || c == 0x2210 || c == 0x2211
      || c == 0x221a || c == 0x222b || c == 0x22a4 || c == 0x22a5 || c == 0x22a2 || (c >= 0x22c0 && c <= 0x22c3)) return false;
  return c >= 0x2208 && c <= 0x22ff;
}

/* Keywords that continue the statement above them when in the same column. */
static bool is_continuation_word(const char *w) {
  static const char *const words[] = {"else", "then", "with", "from", "where", "using", "at",
    "generalizing", "deriving", "extends", "termination_by", "decreasing_by", "do", "in", NULL};
  for (int i = 0; words[i]; i++) if (!strcmp(w, words[i])) return true;
  return false;
}

/* The keywords at the start of a file. */
static bool is_header_word(const char *w) {
  return !strcmp(w, "import") || !strcmp(w, "module") || !strcmp(w, "prelude");
}

/*
 * After `{` or `with`: does a `field := value` item follow, i.e. is there a
 * `:=` before anything that a field's name and binders can't contain?
 */
static bool at_field_assignment(TSLexer *lexer) {
  int depth = 0;
  for (int n = 0; n < 400 && !lexer->eof(lexer); n++) {
    int32_t c = lexer->lookahead;
    if (depth == 0 && is_id_first(c)) {
      char word[5] = {0};
      unsigned len = 0;
      while (is_id_rest(lexer->lookahead)) {
        if (len < 4) word[len] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
        len++;
        advance(lexer);
      }
      if (len == 4 && !strcmp(word, "with")) return false;
      continue;
    }
    if (c == '(' || c == '{' || c == '[' || c == 0x27e8 || c == 0x2983) depth++;
    else if (c == ')' || c == '}' || c == ']' || c == 0x27e9 || c == 0x2984) { if (--depth < 0) return false; }
    else if (depth == 0 && c == ':') { advance(lexer); return lexer->lookahead == '='; }
    else if (depth == 0 && c != ' ' && c != '\n' && c != '\r' && c != '.' && c != ID_BEGIN_ESCAPE && c != ID_END_ESCAPE
        && !is_id_rest(c)) return false;
    advance(lexer);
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
 * Layout tokens are zero-width and end before any whitespace. Ending two
 * blocks at once, or ending one and separating the next item, takes several
 * tokens at one position, so none of them may consume the line break.
 */
/* The column of a line break plus 1, or 0 if the lexer isn't at one. */
static uint16_t line_end(TSLexer *lexer) {
  return lexer->lookahead == '\n' || lexer->lookahead == '\r' ? (uint16_t)lexer->get_column(lexer) + 1 : 0;
}

static enum LayoutResult scan_layout(struct Scanner *scanner, TSLexer *lexer, const bool *valid) {
#define EMIT(token) do { lexer->result_symbol = (token); return LAYOUT_TOKEN; } while (0)
  /* The parser needs an error to insert the missing bracket, and the token that comes after it. */
  static const bool after_unclosed[ERROR_SENTINEL + 1] = {
    [CLOSE] = true, [DEDENT] = true, [COMMAND_START] = true, [END_OF_FILE] = true};
  const bool unclosed = valid[MISSING_CLOSE];
  if (unclosed) valid = after_unclosed;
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
    uint32_t i = find_open(scanner, K_HEAD);
    if (i) scanner->open.size = i;
    EMIT(HEAD_END);
  }

  uint32_t indent = 0;
  bool newline = false, comment = false, minus = false, space = false;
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
      if (!newline) return LAYOUT_STOP;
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
  while (*array_get(&scanner->open, inner) == bracket(K_HEAD)) inner--;
  const bool in_head = inner != scanner->open.size - 1;
  const uint16_t entry = *array_get(&scanner->open, inner);
  uint32_t outer = inner;
  while (!is_block(*array_get(&scanner->open, outer))) outer--;
  const bool nested = inner > 0;
  const bool block = nested && is_block(entry);
  const bool fields = entry & COMMA_FLAG;
  const uint16_t top = column_of(*array_get(&scanner->open, outer));
#define POP() do { scanner->open.size = inner; } while (0)
#define NEXT_ITEM() do { \
    scanner->open.size = inner + 1; \
    *array_back(&scanner->open) &= ~ABANDONED_FLAG; \
    scanner->item = item; \
    EMIT(NEWLINE); \
  } while (0)
/* End the innermost block or bracket, or give up what the parser is reading if it can't end here. */
#define CLOSE_ONE() do { \
    if (block ? valid[DEDENT] : valid[CLOSE]) { POP(); EMIT(block ? DEDENT : UNCLOSED); } \
    if (abandon(scanner, 0)) EMIT(ABANDONED_ITEM); \
    scanner->open.size = 1; \
    EMIT(ABANDONED_COMMAND); \
  } while (0)

  /* A command keyword in column 0 ends everything that is still open, even
     brackets. If the grammar doesn't allow a command here, the token makes the
     parser recover at the top level instead of reading on. */
  const bool in_code = valid[SCANNED_IDENT] || valid[DEDENT] || valid[NEWLINE] || valid[BLOCK_START] || valid[COMMAND_START] || valid[CLOSE];
  /* The parser has accepted a token that doesn't fit, see "Follow sets" in the grammar. */
  if (valid[NEVER] && !in_code) {
    if (!newline) return none;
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
    if (valid[END_OF_FILE]) EMIT(END_OF_FILE);
  }
  bool word_read = false, ascii = true;
  const bool deeper = newline && indent > 0;
  const bool at_top = !nested && valid[COMMAND_START] && !(deeper && (valid[BLOCK_START] || valid[INDENT]));
  const bool in_column_0 = newline && indent == 0 && !(valid[DEDENT] && block && top > 0);
  if (!eof && !minus && in_code && (in_column_0 || at_top)) {
    const bool only_command = !nested && valid[COMMAND_START] && !valid[CLOSE] && !valid[SCANNED_IDENT] && !valid[INDENT] && !valid[BLOCK_START];
    /* Looking up the column is slow, so only do it at the start of a file, where there is no line break. */
    const bool line_start = newline || (only_command && lexer->get_column(lexer) == 0);
    bool command = false;
    if (c == '@' || c == '#') {
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return none;
      advance(lexer);
      command = c == '@' ? lexer->lookahead == '[' : lexer->lookahead >= 'a' && lexer->lookahead <= 'z';
      if (command && c == '#' && !(newline && indent == 0)) command = false; /* `#s` is also a prefix operator */
      if (!command) return LAYOUT_STOP;
    } else if (c >= 'a' && c <= 'z') {
      word_read = true;
      ascii = scan_word(lexer, word);
      command = is_command_word(word) && lexer->lookahead != '.';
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
    if (command) {
      /* Close the blocks one by one even if the grammar doesn't allow it here:
         tree-sitter only looks back a few levels when it recovers, too few to
         get from a nested block to the top level at once. */
      if (nested) CLOSE_ONE();
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return LAYOUT_STOP;
      scanner->open.size = 1;
      scanner->item = 0;
      EMIT(COMMAND_START);
    }
    /* An unknown command: the parser recovers after this token. */
    if (only_command && line_start && word_read && !is_continuation_word(word) && !is_header_word(word)) EMIT(COMMAND_START);
    if (word_read) none = comment ? LAYOUT_STOP : ascii ? LAYOUT_WORD : LAYOUT_UNICODE_WORD;
  }

  /* A doc comment in column 0 belongs to the next command, so it ends everything as well,
     except the list in `@[to_additive /-- … -/]`. */
  const bool attributes = inner == 1 && entry == bracket(K_BRACKET);
  if (c == '/' && in_code && in_column_0 && (nested || unclosed) && !block && !attributes && !comment) {
    advance(lexer);
    if (lexer->lookahead != '-') return LAYOUT_STOP;
    advance(lexer);
    if (lexer->lookahead == '-' || lexer->lookahead == '!') {
      if (nested) CLOSE_ONE();
      EMIT(COMMAND_START);
    }
    return LAYOUT_COMMENT;
  }

  if (valid[FIELDS_START] || valid[BRACE_START]) {
    uint32_t column = newline || minus ? indent : lexer->get_column(lexer);
    if (valid[FIELDS_START] && !minus && (is_id_first(c) || c == ID_BEGIN_ESCAPE) && at_field_assignment(lexer)) {
      push_block(scanner, column, COMMA_FLAG);
      EMIT(FIELDS_START);
    }
    if (valid[BRACE_START]) EMIT(BRACE_START);
    return LAYOUT_STOP;
  }
  if (valid[BLOCK_START] && !eof && c != '/') {
    uint32_t column = newline || minus ? indent : lexer->get_column(lexer);
    if (newline ? column > top || (column == top && outer > 0) : !is_closer(c) && c != ',') {
      push_block(scanner, column, newline ? COMMA_FLAG : 0);
      EMIT(BLOCK_START);
    }
    /* Otherwise the block is empty, and the line is an item or the end of an enclosing one. */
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

  if (!newline) {
    /* A `,` ends a block on one line if it can belong to something around it. */
    if (c == ',' && block && !in_head && !fields && valid[DEDENT]) { POP(); EMIT(DEDENT); }
    goto opening;
  }
  if (valid[INDENT] && indent > top && c != '|') {
    push_block(scanner, indent, COMMA_FLAG);
    EMIT(INDENT);
  }
  if (block) {
    /* The steps of a `calc` may be indented less than its first step. */
    if (c == '_' && valid[NEWLINE] && valid[DEDENT] && indent < top) {
      uint32_t o = inner - 1;
      while (!is_block(*array_get(&scanner->open, o))) o--;
      if (indent > column_of(*array_get(&scanner->open, o))) {
        advance(lexer);
        if (lexer->lookahead == ' ') {
          POP();
          push_block(scanner, indent, COMMA_FLAG);
          scanner->item = item;
          EMIT(NEWLINE);
        }
        POP();
        EMIT(DEDENT);
      }
    }
    if (valid[DEDENT] && indent < top) { POP(); EMIT(DEDENT); }
    if (valid[NEWLINE] && indent == top) {
      if (is_infix_start(c)) return none;
      if (c == '<') {
        advance(lexer);
        if (lexer->lookahead == '-') NEXT_ITEM();
        return LAYOUT_STOP;
      }
      if (c >= 'a' && c <= 'z') {
        if (!word_read) scan_word(lexer, word);
        /* `where` can be in the column of the block before it, but isn't a part of it. */
        if (!strcmp(word, "where") && valid[DEDENT]) { POP(); EMIT(DEDENT); }
        if (is_continuation_word(word)) return LAYOUT_STOP;
      }
      NEXT_ITEM();
    }
  }
opening:
  /* Opening brackets */
  if (none == LAYOUT_NONE) {
    static const struct { int32_t c; uint8_t kind, token; } brackets[] = {
      {'(', K_PAREN, LPAREN}, {'[', K_BRACKET, LBRACKET}, {0x27e8, K_ANGLE, LANGLE}, {0x2039, K_GUILLEMET, LGUILLEMET},
      {0x27e6, K_QUOTIENT, LQUOTIENT},
      {0x230a, K_FLOOR, LFLOOR}, {0x2308, K_CEIL, LCEIL}, {0x2045, K_LIE, LLIE}, {0x27ea, K_INNER, LINNER}, {0x2983, K_STRICT, LSTRICT}};
    for (unsigned i = 0; i < sizeof brackets / sizeof *brackets; i++) if (c == brackets[i].c) {
      enum TokenType t = brackets[i].token;
      if (c == '(' && valid[IMMEDIATE_LPAREN] && !space) t = IMMEDIATE_LPAREN;
      if (c == '[' && valid[IMMEDIATE_LBRACKET] && !space) t = IMMEDIATE_LBRACKET;
      if (!valid[t]) return none;
      advance(lexer);
      open_bracket(scanner, lexer, brackets[i].kind, t);
      return LAYOUT_TOKEN;
    }
    if (c == '{' && (valid[LBRACE] || valid[LBRACES])) {
      advance(lexer);
      lexer->mark_end(lexer);
      if (valid[LBRACES] && lexer->lookahead == '{') { advance(lexer); open_bracket(scanner, lexer, K_BRACES, LBRACES); return LAYOUT_TOKEN; }
      if (!valid[LBRACE]) return LAYOUT_STOP;
      open_bracket(scanner, lexer, K_BRACE, LBRACE);
      return LAYOUT_TOKEN;
    }
  }
#undef EMIT
#undef POP
#undef NEXT_ITEM
#undef CLOSE_ONE
  return none;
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

  enum LayoutResult r = scan_layout(scanner, lexer, valid_symbols);
  if (r == LAYOUT_TOKEN) return true;
  if (r == LAYOUT_STOP) return false;
  if (r == LAYOUT_COMMENT) return scan_comment(lexer, valid_symbols);
  if (r == LAYOUT_WORD || r == LAYOUT_UNICODE_WORD) {
    if (lexer->lookahead == '"' || lexer->lookahead == '#') return valid_symbols[RAW_STRING_LITERAL] && scan_raw_string_after_r(lexer);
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
    return scan_comment(lexer, valid_symbols);
  }

  /* `set x := v` binds a name, but `set` is also a function on states. */
  if (lexer->lookahead == 's' && valid_symbols[SCANNED_IDENT]) {
    advance(lexer);
    if (lexer->lookahead == 'e') {
      advance(lexer);
      if (lexer->lookahead == 't') {
        advance(lexer);
        if (lexer->lookahead == ' ') {
          lexer->mark_end(lexer);
          if (at_binding(lexer)) return false;
          lexer->result_symbol = SCANNED_IDENT;
          return true;
        }
      }
    }
    return scan_identifier_continue(lexer, false);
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
  unsigned offset = sizeof s->item;
  memcpy(buffer, &s->item, sizeof s->item);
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
  unsigned offset = sizeof s->item;
  s->item = 0;
  if (length >= offset) memcpy(&s->item, buffer, sizeof s->item);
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
