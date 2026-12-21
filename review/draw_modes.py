"""Plot three logarithmic lifts. Floating point is used only for the figure."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).

from cmath import cosh, sinh
from math import pi
from pathlib import Path

COEFFICIENTS = (2.7153, 0.4374, 0.1424, 0.06)
PHASES = (0, 1.1, 2.4)
INK, TEAL, MUTE, LINE = "#182C3E", "#006960", "#476073", "#C5D6D9"


def image(y, n):
    z = 1j * y
    for j in range(n, -1, -1):
        m = 27**j
        w = m * z + 1j * PHASES[j]
        assert abs(w.real) <= 0.16
        z += sum(
            a * (cosh if k % 2 else sinh)(k * w)
            for k, a in enumerate(COEFFICIENTS, start=1)
        ) / m
    return z


def main():
    xml = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1500" height="650" '
        'viewBox="0 0 1500 650">',
        '<title>First three conformal compositions in the logarithmic plane</title>',
        '<rect width="1500" height="650" fill="white"/>',
        '<g font-family="Helvetica,Arial,sans-serif">',
    ]
    add = xml.append

    def text(x, y, msg, size, color, weight="normal"):
        add(
            f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
            f'font-size="{size}" font-weight="{weight}">{msg}</text>'
        )

    for n, x in enumerate((250, 750, 1250)):
        text(x, 47, f"N = {n}", 34, INK, "bold")
        count = (512, 4608, 49152)[n]
        points = [image(2 * pi * j / count - pi, n) for j in range(count + 1)]
        dist = sum(abs(a - b) for a,b in zip(points,points[1:]))
        text(x, 608, f"Sampled length  {dist:.2f}", 27, MUTE)
        add(
            f'<path d="M{x-224} 320h448 M{x} 86v468" fill="none" stroke="{LINE}" '
            'stroke-width="1.5" stroke-dasharray="6 6"/>'
        )
        line = " ".join(
            f"{x+69*z.real:.3f},{320-69*z.imag:.3f}" for z in points
        )
        width = (4,3.2,1.9)[n]
        add(
            f'<polyline points="{line}" fill="none" stroke="{TEAL}" '
            f'stroke-linejoin="round" stroke-width="{width}"/>'
        )
        for z in (points[0],points[-1]):
            add(
                f'<circle cx="{x+69*z.real:.3f}" cy="{320-69*z.imag:.3f}" '
                f'r="6" fill="{INK}"/>'
            )
    add("</g></svg>")
    Path(__file__).with_name("modes.svg").write_text("\n".join(xml)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
