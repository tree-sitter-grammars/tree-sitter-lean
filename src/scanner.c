/*
 * External scanner for tree-sitter-lean.
 *
 * Externalized tokens:
 *   1. `_scanned_ident` — dotted, `«quoted»`, or Unicode identifiers.
 *      Plain ASCII single-component idents go through tree-sitter's
 *      internal lexer so word/keyword extraction works.
 *   2. Nested block/doc/module-doc comments.
 *   3. Raw string literals with matched `#`-delimiter counts.
 *   4. Layout tokens that delimit blocks and their items: `_indent`,
 *      `_block_start`, `_fields_start`, `_newline`, `_dedent`.
 *   5. `_command_start`, before a command keyword in column 0. It limits the
 *      effect of an error to one command.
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

enum TokenType {
  SCANNED_IDENT,
  BLOCK_COMMENT,
  DOC_COMMENT,
  MODULE_DOC_COMMENT,
  RAW_STRING_LITERAL,
  INDENT,
  DEDENT,
  NEWLINE,
  NORM_OPEN,
  BLOCK_START,
  FIELDS_START,
  BRACE_START,
  COMMAND_START,
  COMMAND_EXPECTED,
  ERROR_SENTINEL,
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

/*
 * Indent stack: each entry is the column (in columns, not bytes) of an
 * open tactic/do block. Always contains at least one entry — the base
 * (0). Tokens push and pop based on observed line indentation.
 */
struct Scanner {
  Array(uint16_t) indents;
};

static inline void advance(TSLexer *lexer) { lexer->advance(lexer, false); }
static inline void skip(TSLexer *lexer)    { lexer->advance(lexer, true); }

/* ---------- identifier --------------------------------------------------- */

/*
 * Consume a single identifier part: `«…»` or `isIdFirst isIdRest*`.
 * Three out-params are vestigial from an earlier keyword-deferral
 * approach; kept so callers don't need to change shape.
 */
static bool scan_ident_part(TSLexer *lexer,
                            char *buf, size_t buf_size,
                            size_t *out_len, bool *out_is_ascii) {
  (void)buf; (void)buf_size;
  *out_len = 0;
  *out_is_ascii = true;

  int32_t c = lexer->lookahead;
  if (c == ID_BEGIN_ESCAPE) {
    *out_is_ascii = false;
    advance(lexer);
    while (lexer->lookahead != 0
        && lexer->lookahead != ID_END_ESCAPE
        && lexer->lookahead != '\n') {
      advance(lexer);
    }
    if (lexer->lookahead != ID_END_ESCAPE) return false;
    advance(lexer);
    return true;
  }
  if (!is_id_first(c)) return false;

  do {
    if (lexer->lookahead >= 0x80) *out_is_ascii = false;
    advance(lexer);
  } while (is_id_rest(lexer->lookahead));

  return true;
}

/*
 * Continue scanning an identifier after `len` chars have already been
 * consumed and buffered in `buf`. Used by the dispatch when a leading
 * character (e.g. `r`, `s`, `m`) was eaten to peek for a non-identifier
 * token but turned out to belong to an identifier after all.
 */
/*
 * Continue scanning an identifier after the first character has been
 * consumed. `seen_unusual` tracks whether anything beyond a plain ASCII
 * single-component identifier has been seen — non-ASCII, an escape, or
 * a dot-continuation. If nothing unusual appears, the scanner returns
 * false so tree-sitter's internal lexer (with its keyword-extraction)
 * handles the token instead.
 */
static bool scan_identifier_continue(TSLexer *lexer, bool seen_unusual) {
  while (is_id_rest(lexer->lookahead)) {
    if (lexer->lookahead >= 0x80) seen_unusual = true;
    advance(lexer);
  }
  lexer->mark_end(lexer);

  while (lexer->lookahead == '.') {
    advance(lexer);
    int32_t next = lexer->lookahead;
    if (next != ID_BEGIN_ESCAPE && !is_id_first(next)) break;
    seen_unusual = true;
    char dummy_buf[2];
    size_t dummy_len;
    bool dummy_ascii;
    if (!scan_ident_part(lexer, dummy_buf, sizeof(dummy_buf),
                         &dummy_len, &dummy_ascii)) break;
    lexer->mark_end(lexer);
  }

  if (!seen_unusual) return false;
  lexer->result_symbol = SCANNED_IDENT;
  return true;
}

static bool scan_identifier(TSLexer *lexer) {
  int32_t c = lexer->lookahead;
  if (c == ID_BEGIN_ESCAPE) {
    char dummy_buf[2];
    size_t dummy_len;
    bool dummy_ascii;
    if (!scan_ident_part(lexer, dummy_buf, sizeof(dummy_buf),
                         &dummy_len, &dummy_ascii)) return false;
    lexer->mark_end(lexer);
    while (lexer->lookahead == '.') {
      advance(lexer);
      int32_t next = lexer->lookahead;
      if (next != ID_BEGIN_ESCAPE && !is_id_first(next)) break;
      if (!scan_ident_part(lexer, dummy_buf, sizeof(dummy_buf),
                           &dummy_len, &dummy_ascii)) break;
      lexer->mark_end(lexer);
    }
    lexer->result_symbol = SCANNED_IDENT;
    return true;
  }
  if (!is_id_first(c)) return false;
  bool seen_unusual = (c >= 0x80);
  advance(lexer);
  return scan_identifier_continue(lexer, seen_unusual);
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

/*
 * Dispatch among `/- … -/`, `/-- … -/`, `/-! … -/` based on the third
 * character after the opening `/-`. The caller has consumed nothing yet.
 */
static bool scan_block_or_doc_comment(TSLexer *lexer,
                                      const bool *valid_symbols) {
  if (lexer->lookahead != '/') return false;
  advance(lexer);
  if (lexer->lookahead != '-') return false;
  advance(lexer);

  int kind;
  if (lexer->lookahead == '-' && valid_symbols[DOC_COMMENT]) {
    advance(lexer);
    /* Avoid eating `/---` style ASCII rulers as doc comments? Lean does
       treat them as doc comments, so accept. */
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

/* Read an identifier component, as far as it fits. */
static void scan_word(TSLexer *lexer, char word[32]) {
  unsigned n = 0;
  while (is_id_rest(lexer->lookahead)) {
    if (n < 31) word[n] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
    n++; lexer->advance(lexer, false);
  }
  word[n < 31 ? n : 31] = 0;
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
    lexer->advance(lexer, false);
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
    "universe", "unsafe", "variable", NULL};
  for (int i = 0; words[i]; i++) if (!strcmp(w, words[i])) return true;
  return false;
}

/* ---------- layout (indent / dedent / newline) -------------------------- */

enum LayoutResult {
  LAYOUT_NONE,   /* no token; only whitespace was consumed */
  LAYOUT_TOKEN,
  LAYOUT_WORD,   /* no token, but the lexer has consumed the start of an identifier */
  LAYOUT_STOP,   /* no token, but the lexer has moved past more than whitespace */
};

static bool is_closer(int32_t c) {
  return c == ')' || c == ']' || c == '}' || c == 0x27e9 /* ⟩ */ || c == 0x203a /* › */
      || c == 0x27e7 /* ⟧ */ || c == 0x27eb /* ⟫ */ || c == 0x230b /* ⌋ */ || c == 0x2309 /* ⌉ */
      || c == 0x2046 /* ⁆ */;
}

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
    "generalizing", "deriving", "termination_by", "decreasing_by", "do", "in", NULL};
  for (int i = 0; words[i]; i++) if (!strcmp(w, words[i])) return true;
  return false;
}

/* The top bit marks a block that a `,` doesn't end: a list of fields, or one that starts on a new line. */
#define COMMA_FLAG 0x8000

/*
 * After `{` or `with`: does a `field := value` item follow, i.e. is there a
 * `:=` before anything that a field's name and binders can't contain?
 */
static bool at_field_assignment(TSLexer *lexer) {
  int depth = 0;
  for (int n = 0; n < 400 && !lexer->eof(lexer); n++) {
    int32_t c = lexer->lookahead;
    if (depth == 0 && is_id_first(c)) {
      char word[5] = {0}; unsigned len = 0;
      while (is_id_rest(lexer->lookahead)) {
        if (len < 4) word[len] = lexer->lookahead < 0x80 ? (char)lexer->lookahead : '?';
        len++; lexer->advance(lexer, false);
      }
      if (len == 4 && !strcmp(word, "with")) return false;
      continue;
    }
    if (c == '(' || c == '{' || c == '[' || c == 0x27e8 || c == 0x2983) depth++;
    else if (c == ')' || c == '}' || c == ']' || c == 0x27e9 || c == 0x2984) { if (--depth < 0) return false; }
    else if (depth == 0 && c == ':') { lexer->advance(lexer, false); return lexer->lookahead == '='; }
    else if (depth == 0 && c != ' ' && c != '\n' && c != '\r' && c != '.' && c != ID_BEGIN_ESCAPE && c != ID_END_ESCAPE && !is_id_rest(c)) return false;
    lexer->advance(lexer, false);
  }
  return false;
}

/*
 * Layout tokens are zero-width and end before any whitespace. Ending two
 * blocks at once, or ending one and separating the next item, takes several
 * tokens at one position, so none of them may consume the line break.
 */
static enum LayoutResult scan_layout(struct Scanner *scanner, TSLexer *lexer, const bool *valid) {
  lexer->mark_end(lexer);
  uint32_t indent = 0;
  bool newline = false, comment = false, minus = false;
  for (;;) {
    int32_t c = lexer->lookahead;
    if (lexer->eof(lexer)) { newline = true; indent = 0; break; }
    if (c == '\n') { indent = 0; newline = true; }
    else if (c == ' ') indent++;
    else if (c == '\t') indent += 8;
    else if (c == '-') {
      uint32_t column = newline ? indent : lexer->get_column(lexer);
      lexer->advance(lexer, false);
      if (lexer->lookahead != '-') { minus = true; indent = column; break; }
      /* Line comments don't take part in layout; look at the next line. */
      if (!newline) return LAYOUT_STOP;
      comment = true;
      while (lexer->lookahead != '\n' && !lexer->eof(lexer)) lexer->advance(lexer, false);
      continue;
    }
    else if (c != '\r') break;
    lexer->advance(lexer, !comment);
  }

  char word[32] = {0};
  enum LayoutResult none = comment || minus ? LAYOUT_STOP : LAYOUT_NONE;
  const bool eof = lexer->eof(lexer);
  const int32_t c = minus ? '-' : lexer->lookahead;
  const bool fields = *array_back(&scanner->indents) & COMMA_FLAG;
  const uint16_t top = *array_back(&scanner->indents) & ~COMMA_FLAG;
  const bool nested = scanner->indents.size > 1;

  /* A command keyword in column 0 ends everything that is still open, even
     brackets. If the grammar doesn't allow a command here, the token makes the
     parser recover at the top level instead of reading on. */
  const bool in_code = valid[SCANNED_IDENT] || valid[DEDENT] || valid[NEWLINE] || valid[BLOCK_START] || valid[COMMAND_START];
  /* So does the end of the file (see below for why this is one by one). */
  if (eof && nested && in_code) {
    array_pop(&scanner->indents);
    lexer->result_symbol = DEDENT;
    return LAYOUT_TOKEN;
  }
  bool word_read = false;
  if (newline && indent == 0 && !eof && !minus && in_code && !(valid[DEDENT] && nested && top > 0)) {
    bool command = false;
    if (c == '@' || c == '#') {
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return none;
      lexer->advance(lexer, false);
      command = c == '@' ? lexer->lookahead == '[' : lexer->lookahead >= 'a' && lexer->lookahead <= 'z';
      if (!command) return LAYOUT_STOP;
    } else if (c >= 'a' && c <= 'z') {
      word_read = true;
      scan_word(lexer, word);
      command = is_command_word(word) && lexer->lookahead != '.';
      /* `public meta import` belongs to the header of the file. */
      while (!strcmp(word, "public") || !strcmp(word, "meta")) {
        if (lexer->lookahead != ' ') break;
        while (lexer->lookahead == ' ') lexer->advance(lexer, false);
        scan_word(lexer, word);
        if (!strcmp(word, "import")) return LAYOUT_STOP;
      }
    }
    if (command) {
      /* Close the blocks one by one even if the grammar doesn't allow it here:
         tree-sitter only looks back a few levels when it recovers, too few to
         get from a nested block to the top level at once. */
      if (nested) { array_pop(&scanner->indents); lexer->result_symbol = DEDENT; return LAYOUT_TOKEN; }
      if (valid[COMMAND_EXPECTED] && !valid[COMMAND_START]) return LAYOUT_STOP;
      array_clear(&scanner->indents);
      array_push(&scanner->indents, 0);
      lexer->result_symbol = COMMAND_START;
      return LAYOUT_TOKEN;
    }
    if (word_read) none = comment ? LAYOUT_STOP : LAYOUT_WORD;
  }

#define EMIT(token) do { lexer->result_symbol = (token); return LAYOUT_TOKEN; } while (0)
  if (valid[FIELDS_START] || valid[BRACE_START]) {
    uint32_t column = newline || minus ? indent : lexer->get_column(lexer);
    if (valid[FIELDS_START] && !minus && (is_id_first(c) || c == ID_BEGIN_ESCAPE) && at_field_assignment(lexer)) {
      array_push(&scanner->indents, (uint16_t)column | COMMA_FLAG);
      EMIT(FIELDS_START);
    }
    if (valid[BRACE_START]) EMIT(BRACE_START);
    return LAYOUT_STOP;
  }
  if (valid[BLOCK_START] && !eof && (c != '/' )) {
    uint32_t column = newline ? indent : minus ? indent : lexer->get_column(lexer);
    if (newline ? column > top || (column == top && nested) : !is_closer(c) && c != ',') {
      array_push(&scanner->indents, (uint16_t)column | (newline ? COMMA_FLAG : 0));
      EMIT(BLOCK_START);
    }
    /* Otherwise the block is empty, and the line is an item or the end of an enclosing one. */
  }
  if (!newline) {
    if (valid[DEDENT] && nested && (is_closer(c) || (c == ',' && valid[NEWLINE] && !fields))) {
      array_pop(&scanner->indents);
      EMIT(DEDENT);
    }
    return none;
  }
  if (valid[INDENT] && indent > top && c != '|') {
    array_push(&scanner->indents, (uint16_t)indent | COMMA_FLAG);
    EMIT(INDENT);
  }
  /* The steps of a `calc` may be indented less than its first step. */
  if (c == '_' && valid[NEWLINE] && valid[DEDENT] && nested && indent < top
      && indent > (*array_get(&scanner->indents, scanner->indents.size - 2) & ~COMMA_FLAG)) {
    lexer->advance(lexer, false);
    if (lexer->lookahead == ' ') { *array_back(&scanner->indents) = (uint16_t)indent | COMMA_FLAG; EMIT(NEWLINE); }
    array_pop(&scanner->indents);
    EMIT(DEDENT);
  }
  if (valid[DEDENT] && nested && (indent < top || eof || is_closer(c))) {
    array_pop(&scanner->indents);
    EMIT(DEDENT);
  }
  if (valid[NEWLINE] && indent == top && !eof) {
    if (is_infix_start(c) || is_closer(c)) return none;
    if (c == '<') {
      lexer->advance(lexer, false);
      if (lexer->lookahead == '-') EMIT(NEWLINE);
      return LAYOUT_STOP;
    }
    if (c >= 'a' && c <= 'z') {
      if (!word_read) scan_word(lexer, word);
      if (is_continuation_word(word)) return LAYOUT_STOP;
    }
    EMIT(NEWLINE);
  }
#undef EMIT
  return none;
}

/* ---------- error recovery ------------------------------------------------ */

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
 * During recovery, tree-sitter ignores empty tokens, so this COMMAND_START
 * includes the line break. If there is no way back to the top level, the
 * command is skipped as a whole. Otherwise tree-sitter might prefer to skip
 * only its keyword and to read the rest as a part of what is still open.
 */
static bool scan_recovery(struct Scanner *scanner, TSLexer *lexer) {
  bool newline = false;
  if (lexer->get_column(lexer) == 0 && at_command(lexer)) {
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
    advance(lexer);
  }
  if (!newline || lexer->eof(lexer) || lexer->get_column(lexer) != 0) return false;
  lexer->mark_end(lexer);
  if (!at_command(lexer)) return false;
  array_clear(&scanner->indents);
  array_push(&scanner->indents, 0);
  lexer->result_symbol = COMMAND_START;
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
  if (r == LAYOUT_WORD) {
    if (lexer->lookahead == '"' || lexer->lookahead == '#') return valid_symbols[RAW_STRING_LITERAL] && scan_raw_string_after_r(lexer);
    return valid_symbols[SCANNED_IDENT] && scan_identifier_continue(lexer, false);
  }

  /* Skip plain whitespace so the rest of the scanner's view matches
     the lexer's. */
  while (lexer->lookahead == ' '
      || lexer->lookahead == '\t'
      || lexer->lookahead == '\r'
      || lexer->lookahead == '\n') {
    skip(lexer);
  }

  /* Lean parses norms as `atomic("‖" noWs) term noWs "‖"`: only an opening
     bar is directly followed by an operand. The closing bar is an ordinary
     token, so it doesn't stop tree-sitter from merging states. */
  if (lexer->lookahead == NORM_BAR && valid_symbols[NORM_OPEN]) {
    advance(lexer);
    int32_t c = lexer->lookahead;
    if (is_id_first(c) || is_digit_ascii(c) || c == NORM_BAR || c == '(' || c == '[' || c == '{' || c == '-' || c == '@' || c == '$'
        || c == '.' || c == 0x27e8 || c == 0xb7 || c == 0x2191 || c == 0x21d1 || c == 0x222b || c == 0x2211 || c == 0x220f
        || c == 0x27ea || c == 0x221a || c == 0xab) {
      lexer->mark_end(lexer);
      lexer->result_symbol = NORM_OPEN;
      return true;
    }
    return false;
  }

  if ((valid_symbols[BLOCK_COMMENT]
    || valid_symbols[DOC_COMMENT]
    || valid_symbols[MODULE_DOC_COMMENT])
      && lexer->lookahead == '/') {
    if (scan_block_or_doc_comment(lexer, valid_symbols)) return true;
    return false;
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

  /* `r` may start either a raw string or an identifier. Both can be
     valid at the same parser position, so we peek past the `r` and
     dispatch based on what follows. If neither path matches, we still
     have to consume the `r` we just ate — fall through as a 1-char
     identifier. */
  if (lexer->lookahead == 'r'
      && (valid_symbols[RAW_STRING_LITERAL] || valid_symbols[SCANNED_IDENT])) {
    advance(lexer);
    int32_t next = lexer->lookahead;
    if (valid_symbols[RAW_STRING_LITERAL]
        && (next == '"' || next == '#')) {
      return scan_raw_string_after_r(lexer);
    }
    if (valid_symbols[SCANNED_IDENT]) {
      /* Continue an identifier that already has one ASCII char. Plain
         single-component idents are handled by tree-sitter's internal
         lexer, so this path only succeeds if a dot continuation or a
         non-ASCII char shows up. */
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
  array_init(&s->indents);
  array_push(&s->indents, 0);
  return s;
}

void tree_sitter_lean_external_scanner_destroy(void *payload) {
  struct Scanner *s = payload;
  array_delete(&s->indents);
  ts_free(s);
}

unsigned tree_sitter_lean_external_scanner_serialize(void *payload, char *buffer) {
  struct Scanner *s = payload;
  unsigned offset = 0;
  for (uint32_t i = 0;
       i < s->indents.size && offset + sizeof(uint16_t) <= TREE_SITTER_SERIALIZATION_BUFFER_SIZE;
       i++) {
    uint16_t v = *array_get(&s->indents, i);
    memcpy(buffer + offset, &v, sizeof v);
    offset += sizeof v;
  }
  return offset;
}

void tree_sitter_lean_external_scanner_deserialize(void *payload,
                                                   const char *buffer,
                                                   unsigned length) {
  struct Scanner *s = payload;
  array_clear(&s->indents);
  unsigned offset = 0;
  while (offset + sizeof(uint16_t) <= length) {
    uint16_t v;
    memcpy(&v, buffer + offset, sizeof v);
    array_push(&s->indents, v);
    offset += sizeof v;
  }
  if (s->indents.size == 0) array_push(&s->indents, 0);
}

bool tree_sitter_lean_external_scanner_scan(void *payload, TSLexer *lexer,
                                            const bool *valid_symbols) {
  return scan((struct Scanner *)payload, lexer, valid_symbols);
}
