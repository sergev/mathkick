# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The greatest common divisor, on 12 and 18."""

from svg import Figure, LARGE, BLUE, GREEN, INK, GREY


def ellipse(f, cx, cy, rx, ry, colour):
    f.path(f"M{cx - rx},{cy} A{rx},{ry} 0 1 0 {cx + rx},{cy} A{rx},{ry} 0 1 0 {cx - rx},{cy} Z",
           stroke=colour[1], width=1.6)


def main():
    f = Figure(940, 300, LARGE)
    ellipse(f, 370, 150, 230, 95, BLUE)
    ellipse(f, 570, 150, 230, 95, GREEN)
    f.text(250, 34, "divisors of 12", 10, fill=BLUE[1], weight="bold")
    f.text(690, 34, "divisors of 18", 10, fill=GREEN[1], weight="bold")
    f.text(235, 142, "4", 11, mono=True)
    f.text(235, 182, "12", 11, mono=True)
    f.text(705, 142, "9", 11, mono=True)
    f.text(705, 182, "18", 11, mono=True)
    for x, y, s in ((420, 135, "1"), (470, 135, "2"), (520, 135, "3")):
        f.text(x, y, s, 11, mono=True)
    f.rect(446, 155, 48, 36, stroke=INK, width=1.6, rx=4)
    f.text(470, 180, "6", 11, mono=True, weight="bold")
    f.line(470, 191, 470, 262, stroke=GREY, dash="3 3")
    f.text(470, 284, "Gcd(12, 18) == 6: every shared divisor divides it", 9.5)
    f.write()


main()
