# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The packages of the standard library, by topic, and their imports."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, ORANGE, GREY


def main():
    f = Figure(940, 440, LARGE)
    w, h = 118, 46

    def row(y, title, colour, names):
        f.text(20, y + 29, title, 10, anchor="start", weight="bold")
        for col, name, axioms in names:
            x = 200 + col * 148
            f.box(x, y, w, h, ORANGE if axioms else colour, name, 9.5, mono=True)

    def arrow(y, a, b):
        """The package in column a imports the one in column b."""
        xa, xb = 200 + a * 148, 200 + b * 148
        if a < b:
            f.arrow(xa + w, y + h / 2, xb - 2, y + h / 2)
        else:
            f.arrow(xa, y + h / 2, xb + w + 2, y + h / 2)

    row(20, "logic", BLUE, [(0, "classical", True), (1, "logic", True), (2, "set", True), (3, "eq", False)])
    arrow(20, 0, 1)
    arrow(20, 2, 1)
    row(100, "small types", GREEN, [(0, "bool", False), (1, "option", False), (2, "sum", False),
                                    (3, "prod", False), (4, "subtype", False)])
    row(180, "sequences", GREEN, [(0, "strings", False), (1, "list", False), (2, "fin", False)])
    arrow(180, 0, 1)
    arrow(180, 1, 2)
    row(260, "numbers", YELLOW, [(0, "rat", False), (1, "nat", False)])
    arrow(260, 0, 1)
    row(340, "structures", PURPLE, [(0, "order", False), (1, "algebra", False)])
    f.arrow(200, 420, 246, 420)
    f.text(256, 426, "imports", 9, anchor="start", fill=GREY)
    f.box(400, 407, 46, 26, ORANGE)
    f.text(456, 426, "uses axioms", 9, anchor="start", fill=GREY)
    f.write()


main()
