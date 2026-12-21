# Introduction

## Computers and Theorem Proving

*Formal verification* uses logical and computational methods to establish claims that are expressed in precise mathematical terms. These can be ordinary mathematical theorems, as well as claims that pieces of hardware or software, network protocols, and mechanical and hybrid systems meet their specifications. In practice, there is no sharp distinction between verifying a piece of mathematics and verifying the correctness of a system. Formal verification describes hardware and software systems in mathematical terms, and then establishing claims about them is a form of theorem proving. Conversely, the proof of a mathematical theorem may require a lengthy computation, and then verifying the theorem requires verifying that the computation does what it is supposed to do.

The gold standard for supporting a mathematical claim is to provide a proof. Twentieth-century developments in logic show that most if not all conventional proof methods can be reduced to a small set of axioms and rules, in any of a number of foundational systems. With this reduction, a computer can help establish a claim in two ways: it can help find a proof in the first place, and it can help verify that a purported proof is correct.

*Automated theorem proving* focuses on finding. Resolution theorem provers, tableau theorem provers, fast satisfiability solvers, and so on establish the validity of formulas in propositional and first-order logic. Other systems provide search and decision procedures for specific languages and domains, such as linear or nonlinear expressions over the integers or the real numbers. Computer algebra systems carry out mathematical computations, establish bounds, or find mathematical objects. A calculation can be viewed as a proof as well, and these systems, too, help establish mathematical claims.

Automated reasoning systems strive for power and efficiency, often at the expense of guaranteed soundness. They can have bugs, and it can be difficult to ensure that their results are correct. In contrast, *interactive theorem proving* focuses on verification: every claim must be supported by a proof in a suitable axiomatic foundation. This sets a very high standard. Every rule of inference and every step of a calculation has to be justified by appealing to prior definitions and theorems, all the way down to basic axioms and rules. Most such systems provide fully elaborated proof objects that can be communicated to other systems and checked independently. Constructing such proofs typically requires much more input from users, but it lets you obtain deeper and more complex proofs.

Mathkick is an interactive theorem prover with automation. It places automated tools in a framework that supports user interaction and the construction of fully specified axiomatic proofs. The goal is to support both mathematical reasoning and reasoning about complex systems.

The logic of Mathkick has a computational interpretation: its functions are programs with a precise semantics, which it can evaluate, and about which it can reason. But Mathkick is for proofs only. It does not compile programs, and evaluation is a way to test definitions and to prove facts by computing.

## About Mathkick

Mathkick is a proof assistant with the look and feel of Go. Code is organized in packages and modules, and uses `func`, `type`, `struct`, and `interface`. Its logic is that of [Lean 4](https://lean-lang.org), a version of dependent type theory.

A small *kernel* checks every definition and every proof. The rest of the system, such as the automation you will meet in this book, only helps you write proofs, and need not be trusted: a mistake in it cannot make a false theorem pass.

To install Mathkick, you need Go 1.24 or later:

```sh
git clone https://github.com/sergev/mathkick.git
cd mathkick
make install    # installs mkick and mverify in ~/.local/bin
```

Mathkick is released under the MIT License.

## About this Book

This book is designed to teach you to develop and verify proofs in Mathkick. Much of the background you will need is not specific to Mathkick at all. To start with, you will learn the logical system it is based on, a version of *dependent type theory* that is powerful enough to prove almost any conventional mathematical theorem, and expressive enough to do it in a natural way. More precisely, it is a version of the Calculus of Constructions with inductive types. Mathkick can define mathematical objects and express mathematical assertions in dependent type theory, and it is also a language for writing proofs.

Because fully detailed axiomatic proofs are so complicated, the challenge of theorem proving is to have the computer fill in as many of the details as possible. You will learn various methods to support this in [dependent type theory](02_dependent_type_theory.md#dependent-type-theory), for example term rewriting, and automated methods for simplifying terms and for arithmetic. Finally, you will learn about features that are specific to Mathkick: the language you use to communicate with the system, and its mechanisms for managing complex theories and data.

Throughout the text you will find examples of code like the one below:

```go
theorem AndCommutative(p, q Prop) p && q -> q && p {
	intro hpq
	hp := hpq.left
	hq := hpq.right
	exact {hq, hp}
}
```

To run an example, put it into a file, with a package clause at the top, and check the file:

```go
package main

theorem AndCommutative(p, q Prop) p && q -> q && p {
	intro {hp, hq}
	exact {hq, hp}
}

#check AndCommutative // AndCommutative(p, q Prop, x p && q) q && p
```

```sh
mkick prove example.math
```

If everything is correct, `mkick prove` prints only the output of directives, such as `#check`. We recommend an editor with Mathkick support, as [VS Code](https://code.visualstudio.com/) with the [Mathkick extension](../doc/Editor.md): it checks the file as you type, and shows what remains to prove at each point of a proof. Run the examples and experiment with the code on your own as you work through the chapters that follow.

## Acknowledgments

*Theorem Proving in Lean 4* is an open access project. Its authors thank many people who contributed corrections, suggestions, examples, and text: Ulrik Buchholz, Kevin Buzzard, Mario Carneiro, Nathan Carter, Eduardo Cavazos, Amine Chaieb, Joe Corneli, William DeMeo, Marcus Klaas de Vries, Ben Dyer, Gabriel Ebner, Anthony Hart, Simon Hudon, Sean Leather, Assia Mahboubi, Gihan Marasingha, Patrick Massot, Christopher John Mazey, Sebastian Ullrich, Floris van Doorn, Daniel Velleman, Théo Zimmerman, Paul Chisholm, Chris Lovett, and Siddhartha Gadgil.
