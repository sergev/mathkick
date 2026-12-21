# Preface

This book teaches you to state and prove theorems in Mathkick, a proof assistant with the syntax of Go. It is an adaptation of [*Theorem Proving in Lean 4*](https://lean-lang.org/theorem_proving_in_lean4/) by Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich, with contributions from the Lean Community.

Serge Vakulenko adapted it to Mathkick in 2026. The story, the order of the chapters, and much of the text are those of the original. These are the changes:

- All examples are in Mathkick, and the text describes Mathkick's syntax, tactics, and library.
- The text is shorter. Sections about features that only Lean has are left out: user-defined notation and macros, options, output parameters and default instances, and functional induction.
- The chapter on Lean's conversion mode is replaced by a section of the chapter on tactics.
- Sections on the automation of Mathkick, its commands, and its editor support are new.

The authors of the original book did not take part in the adaptation, and its mistakes are not theirs.

## License

Like the original, this book is licensed under the [Apache License, Version 2.0](LICENSE). The rest of the Mathkick repository has the MIT license.

## How to read this book

No knowledge of logic or proof assistants is assumed. If you know Go, the syntax will look familiar; if you want a faster start, read the [tutorial](../doc/Tutorial.md) first. Words you do not know are explained in [Terminology](../doc/Terminology.md), and every detail of the language is in the [Language Specification](../doc/Language_Specification.md).

Every example is checked by Mathkick's tests. An example is a whole file without its `package` clause, unless the text says that it continues the previous one. A comment after a directive, as in `#eval 2 + 2 // 4`, shows what the directive prints.
