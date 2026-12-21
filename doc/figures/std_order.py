# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The three classes of std/order."""

from svg import Figure, LARGE, BLUE, GREEN, PURPLE, GREY


def main():
    f = Figure(940, 200, LARGE)
    rows = [
        ("Preorder", BLUE, ["a <= a", "a <= b <= c gives a <= c"]),
        ("PartialOrder", GREEN, ["a <= b and b <= a", "give a == b"]),
        ("LinearOrder", PURPLE, ["a <= b or b <= a,", "and <= is decidable"]),
    ]
    for i, (name, colour, adds) in enumerate(rows):
        x = 15 + i * 320
        f.box(x, 20, 270, 54, colour, name, 10.5, mono=True)
        f.text(x + 135, 108, "adds" if i else "has", 8.5, fill=GREY)
        f.lines(x + 135, 138, adds, 9.5)
        if i:
            f.arrow(x - 50, 47, x - 2, 47)
    f.write()


main()
