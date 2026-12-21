# Theorem Proving in Mathkick

This book teaches theorem proving in Mathkick, from the first definitions to type classes and axioms. No knowledge of logic or proof assistants is needed.

| Chapter | Contents |
|:---|:---|
| [Preface](00_preface.md) | origin, license, and how to read the book |
| [1. Introduction](01_introduction.md) | what theorem proving is about |
| [2. Dependent Type Theory](02_dependent_type_theory.md) | types, functions, definitions, implicit arguments |
| [3. Propositions and Proofs](03_propositions_and_proofs.md) | propositions as types, the logical connectives |
| [4. Quantifiers and Equality](04_quantifiers_and_equality.md) | `forall`, `exists`, `==`, and calculations |
| [5. Tactics](05_tactics.md) | proofs as sequences of tactics, rewriting, automation |
| [6. Interacting with Mathkick](06_interacting_with_mathkick.md) | the commands, packages, attributes, the library |
| [7. Inductive Types](07_inductive_types.md) | defining types, and proofs by induction |
| [8. Induction and Recursion](08_induction_and_recursion.md) | pattern matching, recursive functions, termination |
| [9. Structures and Records](09_structures.md) | types with fields, embedding |
| [10. Type Classes](10_type_classes.md) | interfaces and instances |
| [11. Axioms and Computation](11_axioms_and_computation.md) | extensionality, quotients, choice |

Solutions of the exercises are in [examples/tpil](../examples/tpil/README.md).

## Authors and license

The book is an adaptation of [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) by Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich, with contributions from the Lean Community. Serge Vakulenko adapted it to Mathkick. The [preface](00_preface.md) lists the changes.

Like the original, the book is licensed under the [Apache License 2.0](LICENSE). The rest of the repository has the MIT license.

## Building

`make` in this directory builds `theorem_proving_in_mathkick.pdf`. It needs [pandoc](https://pandoc.org) and [typst](https://typst.app).

Every example is checked by a test, together with the output shown in its comments:

```
go test ./cmd/mkick -run TestSpecification
```
