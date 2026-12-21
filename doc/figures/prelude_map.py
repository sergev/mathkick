# Copyright (c) 2026 Serge Vakulenko
# SPDX-License-Identifier: MIT

"""The files of the prelude, in layers."""

from svg import Figure, LARGE, BLUE, GREEN, YELLOW, PURPLE, GRAY, GREY


def main():
    f = Figure(940, 452, LARGE)

    def layer(y, title, colour, names, x=170, w=750):
        f.text(20, y + 32, title, 10, anchor="start", weight="bold")
        f.box(x, y, w, 52, colour)
        for i, s in enumerate(names):
            f.text(x + w * (i + 0.5) / len(names), y + 32, s, 9.5, mono=True)

    layer(20, "automation", PURPLE, ["simp", "omega"], w=290)
    layer(110, "laws", GREEN, ["nat_*", "int_*"], w=290)
    layer(200, "recursion", YELLOW, ["wf"], w=290)
    layer(290, "basics", BLUE, ["logic", "data", "classes", "decidable"], w=520)
    layer(380, "kernel", GRAY, ["Nat", "Bool", "string literals", "Quot"])
    for y in (110, 200, 290):
        f.arrow(315, y, 315, y - 38)
    f.arrow(315, 380, 315, 342)
    # Checked in a second pass.
    f.rect(500, 20, 420, 232, stroke=GREY, dash="5 4", rx=4)
    f.text(710, 48, "checked last, after Quot", 9.5, fill=GREY)
    f.box(520, 60, 180, 46, PURPLE, "ring", 9.5, mono=True)
    f.box(720, 60, 180, 46, PURPLE, "linarith", 9.5, mono=True)
    f.box(520, 132, 180, 46, GREEN, "algebra", 9.5, mono=True)
    f.box(720, 190, 180, 46, BLUE, "funext", 9.5, mono=True)
    f.arrow(610, 132, 610, 108)
    f.arrow(700, 83, 718, 83)
    f.arrow(460, 150, 518, 150)
    f.arrow(826, 380, 826, 238)
    f.write()


main()
