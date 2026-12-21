# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The functions of std/list, on one small list."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GRAY, GREY


def main():
    f = Figure(940, 520, LARGE)
    c = 46

    def cells(x, y, values, colour, w=c):
        for i, v in enumerate(values):
            f.box(x + i * w, y, w, 38, colour, str(v), 9.5, mono=True)

    f.text(20, 40, "xs", 10.5, anchor="start", mono=True, weight="bold")
    cells(400, 15, [1, 2, 3, 4], BLUE)
    rows = [
        ("xs.Map(f)", [(400, [10, 20, 30, 40], GREEN)], "f(x) = 10 * x"),
        ("xs.Filter(even)", [(400, [2, 4], GREEN)], "those that pass"),
        ("xs.Reverse()", [(400, [4, 3, 2, 1], GREEN)], ""),
        ("xs.Take(3), xs.Drop(3)", [(400, [1, 2, 3], GREEN), (400 + 3 * c + 14, [4], YELLOW)], "joined, they give xs"),
        ("xs.Append({5, 6})", [(400, [1, 2, 3, 4], BLUE), (400 + 4 * c, [5, 6], GREEN)], ""),
    ]
    for i, (name, groups, note) in enumerate(rows):
        y = 72 + i * 50
        f.text(20, y + 25, name, 9.5, anchor="start", mono=True)
        for x, values, colour in groups:
            cells(x, y, values, colour)
        f.text(700, y + 25, note, 9, anchor="start", fill=GREY)
    y = 322
    f.text(20, y + 25, "xs.Zip({true, false})", 9.5, anchor="start", mono=True)
    cells(400, y, ["1, true", "2, false"], GREEN, w=130)
    f.text(700, y + 25, "stops at the shorter", 9, anchor="start", fill=GREY)
    f.box(20, 385, 440, 115, GRAY)
    f.text(240, 413, "xs.Foldr(f, z)", 10, mono=True, weight="bold")
    f.text(240, 448, "f(1, f(2, f(3, f(4, z))))", 9.5, mono=True)
    f.text(240, 482, "z meets the last element first", 9, fill=GREY)
    f.box(480, 385, 440, 115, GRAY)
    f.text(700, 413, "xs.Foldl(f, z)", 10, mono=True, weight="bold")
    f.text(700, 448, "f(f(f(f(z, 1), 2), 3), 4)", 9.5, mono=True)
    f.text(700, 482, "z meets the first element first", 9, fill=GREY)
    f.write()


main()
