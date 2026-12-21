# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The constructors of Int on the number line."""

from svg import Figure, LARGE, BLUE, ORANGE, GREY


def main():
    f = Figure(940, 230, LARGE)
    y = 100
    f.line(20, y, 920, y, stroke=GREY)
    f.head(920, y, 0, GREY)
    f.head(20, y, 3.14159, GREY)
    w = 118
    for i, v in enumerate(range(-3, 4)):
        x = 470 + (i - 3) * 126
        if v < 0:
            f.box(x - w / 2, 28, w, 36, ORANGE, f"NegSucc({-v - 1})", 8, mono=True)
        else:
            f.box(x - w / 2, 28, w, 36, BLUE, f"OfNat({v})", 8, mono=True)
        f.line(x, 64, x, y + 5, stroke=GREY)
        f.text(x, y + 30, str(v).replace("-", "\u2212"), 10)
    f.text(218, 180, "NegSucc(n) is \u2212(n + 1)", 10, fill=ORANGE[1])
    f.text(659, 180, "OfNat(n) is n", 10, fill=BLUE[1])
    f.text(470, 215, "Each integer has one form: there is no second zero.", 9, fill=GREY)
    f.write()


main()
