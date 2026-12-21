# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The classes of std/algebra."""

from svg import Figure, LARGE, BLUE, GREEN, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 460, LARGE)

    def cls(x, y, name, adds, colour, w=200):
        f.box(x, y, w, 60, colour)
        f.text(x + w / 2, y + 26, name, 9.5, mono=True, weight="bold")
        f.text(x + w / 2, y + 49, adds, 8.5, fill=GREY)

    f.text(230, 26, "one operation, Op", 10, weight="bold")
    cls(130, 45, "Semigroup", "Op, associative", BLUE)
    cls(130, 150, "Monoid", "Unit", BLUE)
    cls(15, 255, "Group", "Inv", GREEN)
    cls(245, 255, "CommMonoid", "Op, commutative", GREEN)
    cls(130, 360, "CommGroup", "both", PURPLE)
    f.arrow(230, 105, 230, 148)
    f.arrow(195, 210, 130, 253)
    f.arrow(265, 210, 330, 253)
    f.arrow(130, 315, 195, 358)
    f.arrow(330, 315, 265, 358)
    f.text(600, 26, "Plus and Times", 10, weight="bold")
    cls(500, 45, "Semiring", "Plus, Times, Zero, One", BLUE)
    cls(500, 150, "Ring", "Negate", GREEN)
    f.arrow(600, 105, 600, 148)
    f.text(830, 26, "the prelude", 10, weight="bold", fill=GREY)
    f.box(745, 45, 175, 60, GRAY, "CommSemiring", 9.5, mono=True)
    f.box(745, 150, 175, 60, GRAY, "CommRing", 9.5, mono=True)
    f.arrow(832, 105, 832, 148)
    f.arrow(745, 75, 702, 75, dash="5 4")
    f.arrow(745, 180, 702, 180, dash="5 4")
    f.arrow(520, 300, 566, 300)
    f.text(578, 306, "embedded in", 9, anchor="start", fill=GREY)
    f.arrow(520, 335, 566, 335, dash="5 4")
    f.text(578, 341, "every one is also a", 9, anchor="start", fill=GREY)
    f.write()


main()
