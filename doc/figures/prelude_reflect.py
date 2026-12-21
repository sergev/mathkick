# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""Proof by reflection, as omega and ring do it."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 330, LARGE)
    for x, s in ((165, "1. read"), (470, "2. compute"), (775, "3. conclude")):
        f.text(x, 28, s, 10.5, weight="bold")
    # What each step works on.
    f.box(30, 45, 270, 56, GRAY, "x + y == y + x", 10, mono=True)
    f.box(30, 170, 270, 72, BLUE, "Add(Atom(0), Atom(1))\nAdd(Atom(1), Atom(0))", 8.5, mono=True)
    f.arrow(130, 101, 130, 168)
    f.text(118, 141, "the tactic", 8.5, anchor="end", fill=GREY)
    f.arrow(200, 170, 200, 103)
    f.text(212, 141, "DenoteS", 8.5, anchor="start", fill=GREY)
    f.box(350, 170, 240, 72, YELLOW, "RingCheck(a, b)\n= true", 9.5, mono=True)
    f.arrow(300, 206, 348, 206)
    f.box(640, 170, 270, 72, PURPLE, "RingCheckSound\n(a, b, xs, Eq.Refl)", 9.5, mono=True)
    f.arrow(590, 206, 638, 206)
    f.box(640, 45, 270, 56, GREEN, "a proof of\nx + y == y + x", 9)
    f.arrow(775, 170, 775, 103)
    f.text(165, 275, "data, of type RingExpr", 9, fill=GREY)
    f.text(470, 275, "run by the kernel", 9, fill=GREY)
    f.text(775, 275, "proved once, in the prelude", 9, fill=GREY)
    f.text(470, 315, "omega does the same with Term, Check, and CheckSound", 9.5, fill=GREY)
    f.write()


main()
