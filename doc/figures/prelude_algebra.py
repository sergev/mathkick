# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The ladder of algebraic classes."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GREY


def main():
    f = Figure(940, 420, LARGE)
    rows = [
        ("LinearOrderedField", PURPLE, "<=, <, and their laws", "Rat (std/rat)", "linarith"),
        ("Field", YELLOW, "/, Inv, 0 != 1", "Rat (std/rat)", ""),
        ("CommRing", GREEN, "negation, subtraction", "Int", "ring"),
        ("CommSemiring", BLUE, "+, *, ^, numerals", "Nat", "ring"),
    ]
    for x, s in ((150, "class"), (430, "adds"), (680, "first instance"), (860, "tactic")):
        f.text(x, 30, s, 10, weight="bold")
    for i, (name, colour, adds, inst, tactic) in enumerate(rows):
        y = 50 + i * 94
        f.box(20, y, 260, 54, colour, name, 10, mono=True)
        f.text(430, y + 33, adds, 9.5)
        f.text(680, y + 33, inst, 9.5)
        if tactic:
            f.text(860, y + 33, tactic, 9.5, mono=True)
        if i:
            f.arrow(150, y, 150, y - 38)
            f.text(164, y - 14, "embedded in", 8, anchor="start", fill=GREY)
    f.write()


main()
