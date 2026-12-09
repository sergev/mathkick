# Negative examples

The files in this directory are programs the checker must reject or warn about. The convention follows the Go compiler's `test` directory:

- **Standalone files.** Each file is checked on its own, as a single-file package. The files do not form one package, unlike `examples/`. The exception is [multi/](multi), a module whose packages import each other: a package is checked with those it imports, and its diagnostics may be in their files.
- **Marker.** The first line is `// errorcheck`, possibly followed by options for the check: `-maxmem=size` and `-timeout=duration` (spec §6.1).
- **Expected diagnostics.** A line where the checker must report an error ends with `// ERROR "regexp"`. A line where it must report a warning ends with `// WARNING "regexp"`, and a note of its own, as `trace` reports, with `// NOTE "regexp"`.
- **Matching.** The checker must report a diagnostic matching the regexp on each marked line, and no other diagnostics. Several alternatives can be written in one regexp with `|`.
- **Recovery.** After a lexical or syntax error, the checker skips to the next top-level declaration (spec, Appendix B). So each such case is in a declaration of its own.
- **What is matched.** The regexp is matched against the message text of the GCC-style diagnostic, after `error: ` or `warning: ` (spec, Appendix B). Colors are off when the tests run.

The regexps are deliberately loose, because the wording of messages is not fixed yet. Tighten them as each milestone fixes its messages.

**Running.** The harness is `TestErrorCheck` in [cmd/mkick/errorcheck_test.go](../../../cmd/mkick/errorcheck_test.go). It runs only the files whose milestones are done, listed there: so far those of M3 to M9. The other files must parse without syntax errors, which `syntax` tests check. The files here are formatted with `mkick fmt`, except `lexical.math` and `syntax.math`, which have syntax errors.

## Coverage

Most rejection rules of the spec ([doc/Language_Specification.md](../../../doc/Language_Specification.md)) have a case. Each case is marked with its section in the file.

| File | Rules | Milestone |
|---|---|---|
| [lexical.math](lexical.math) | letters outside the allowed scripts, letter after a prime, reserved and unknown characters, legacy octal, floating-point literals | M3 |
| [syntax.math](syntax.math) | keyword as identifier, chained comparisons, `if` without `else`, mixed named and unnamed parameters, mixed positional and keyed bracket arguments, `goto`, `fallthrough`, brace on the next line, misplaced `Level` | M3 |
| [lookalike.math](lookalike.math) | warnings for mixed scripts and confusable identifiers | M4 |
| [names.math](names.math) | auto-bound implicit, unqualified constructor without expected type, redeclaration, unknown or misplaced attribute; misspelled names, with suggestions | M4, M14 |
| [types.math](types.math) | wrong proof term, `func` returning a proof, `theorem` with a non-proposition statement, logical operator on a non-proposition, conversion without coercion or with two arguments | M4 |
| [universe.math](universe.math) | `Type : Type`, explicit level that does not fit, field in a larger universe | M4 |
| [inductive.math](inductive.math) | non-positive occurrence, unsupported nested occurrence, missing constructor result type, mutual types with different parameters, cycle mixing types and functions | M4 |
| [sorry.math](sorry.math) | warning for `sorry` in tactics and terms | M4 |
| [implicit.math](implicit.math) | implicit argument that cannot be inferred, unsolved hole, undetermined universe level, parameter shadowing a variable, variable used only in a body | M5 |
| [elim.math](elim.math) | eliminating a proof of `exists` or `\|\|` into data | M6 |
| [switch.math](switch.math) | incomplete `switch`, alternatives binding different names, pattern count, destructuring a type with several constructors | M6 |
| [termination.math](termination.math) | non-decreasing recursion, recursion on a larger value, false `decreasing` obligation, self-proving theorem, recursion through an axiom, mutual measures of different types | M6 |
| [tactics.math](tactics.math) | unsolved goals, no goals, failing `rfl`, `rewrite`, `apply`, `intro`, `show`, `exists`, `left`, `unfold`, `revert`, `contradiction`, missing and impossible `case` clauses, `induction` on a non-inductive type, wrong `calc` step; `clear`, `rename`, `specialize`, `generalize`, `subst`, `injection`, `funext`, and `induction … using` errors, `at *` changing nothing | M7, M14 |
| [modules.math](modules.math) | unused import | M9 |
| [multi/](multi) | a module of several packages: an unexported name of another package, an ambiguous method selector, an import cycle | M9 |
| [instances.math](instances.math) | overlapping instances, instance of a non-interface, clashing interface members, clashing embedded fields, undecidable `if` condition, structures without decidable equality, recursion through an instance | M10 |
| [automation.math](automation.math) | `@simp` on a theorem whose left side is a parameter, `simp` without progress and looping, `decide` on a false or open proposition, `omega` and `auto` failures; `@forward` on a construction, `saturate` failure | M11, M19 |
| [memory.math](memory.math), [memory_eval.math](memory_eval.math) | a `decide` and an `#eval` exceeding the memory limit, set by `// errorcheck -maxmem=size`; the rest of the package is not checked | M13 |
| [timeout.math](timeout.math) | an `#eval` exceeding the time limit, set by `// errorcheck -timeout=duration` | M16 |

Not covered yet:
- **File-level problems:** a byte order mark after the start of the file (§3).
