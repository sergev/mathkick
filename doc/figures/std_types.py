# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""What a value of each small type holds."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, GREY


def main():
    f = Figure(940, 350, LARGE)
    rows = [
        ("Option[Nat]", "or", [("Some(7)", BLUE), ("None", BLUE)], "maybe a value"),
        ("Sum[Nat, Bool]", "or", [("Inl(7)", BLUE), ("Inr(true)", GREEN)], "one of two types"),
        ("Prod[Nat, Bool]", "and", [("7", BLUE), ("true", GREEN)], "both"),
        ("Subtype[Nat, p]", "and", [("7", BLUE), ("proof of p(7)", YELLOW)], "a value that satisfies p"),
        ("Fin[10]", "and", [("7", BLUE), ("proof of 7 < 10", YELLOW)], "a number below 10"),
    ]
    for i, (name, link, parts, note) in enumerate(rows):
        y = 15 + i * 66
        f.text(20, y + 30, name, 10, anchor="start", mono=True, weight="bold")
        w = 186
        if link == "and":
            for k, (s, c) in enumerate(parts):
                f.box(230 + k * w, y, w, 46, c, s, 9.5, mono=c is not YELLOW)
        else:
            for k, (s, c) in enumerate(parts):
                f.box(230 + k * (w + 40) - k * 26, y, w - 14, 46, c, s, 9.5, mono=True)
            f.text(230 + w, y + 29, "or", 8.5, fill=GREY)
        f.text(630, y + 30, note, 9.5, anchor="start", fill=GREY)
    f.write()


main()
