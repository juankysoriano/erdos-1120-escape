"""Draw the example in Note V. For illustration only, using floating point."""
# Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
# Project led by Juan Soriano. Mathematics, illustration and code by OpenAI Codex (GPT-6).

from cmath import exp
from math import cos, pi
from pathlib import Path


def poly(z):
    return (z*z - 5*z/3 + 1) * (z*z + 4*z/5 + 1)**2


def derivative(z):
    return 6*z**5 - z**4/3 + 292*z**3/75 - 18*z**2/5 + 146*z/75 - 1/15


def trace_level():
    # Continue the six roots of f(z)=w once around the unit circle.
    c, d = -.545631547600565 + 1.14131828745387j, .54146131337658 + .512065281594057j
    roots = [0j, .075007135114637+0j, c, c.conjugate(), d, d.conjugate()]
    branches = []
    for z in roots:
        points = [z]
        for j in range(1, 2001):
            w = exp(1j*pi*(1-cos(pi*j/2000)))
            for _ in range(5):
                z -= (poly(z)-w) / derivative(z)
            assert abs(poly(z)-w) < 1e-10 and abs(z-points[-1]) < .02
            points.append(z)
        branches.append(points)
    unused = set(range(6))
    while unused:
        start = i = min(unused)
        path = []
        while True:
            unused.remove(i)
            path.extend(branches[i][:-1])
            z = branches[i][-1]
            i = min(range(6), key=lambda k: abs(roots[k]-z))
            assert abs(z-roots[i]) < 1e-9
            if i == start:
                break
        yield path


def simplify(points, tol=.095):
    a, b = points[0], points[-1]
    if len(points) < 3 or abs(a-b) < .001:
        return points
    d, k = max((abs(((z-a)/(b-a)).imag)*abs(b-a), i) for i, z in enumerate(points))
    if d < tol:
        return [a, b]
    return simplify(points[:k+1])[:-1] + simplify(points[k:])


def edge(y):
    left, right = -.00004, 0
    for _ in range(42):
        x = (left+right)/2
        if abs(poly(x+1j*y)) > 1:
            left = x
        else:
            right = x
    return (left+right)/2


a, v = -.016474047571954, .999864293670195
h = .0005657660300586593
p, q = a+1j*v, edge(h)+1j*h
ink, muted, line = "#162e40", "#425f70", "#c5d2d7"
teal, pale, coral, gold = "#076e64", "#d9eee9", "#bd4432", "#ac6710"


def main():
    xml = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1460 850" width="1460" height="850" role="img">',
           '<title>Shortest path for a sextic lemniscate</title>',
           '<desc>The path follows a short boundary arc and leaves tangentially. The straight radius initially enters the forbidden region.</desc>',
           '<rect width="1460" height="850" fill="#ffffff"/>',
           '<defs><clipPath id="disk"><circle cx="356" cy="441" r="248"/></clipPath>',
           '<clipPath id="zoom"><rect x="774" y="195" width="590" height="492"/></clipPath></defs>']
    add = xml.append

    def text(x, y, msg, size=20, color=ink, bold=False, align="start"):
        weight = 700 if bold else 400
        add(f'<text x="{x}" y="{y}" text-anchor="{align}" font-size="{size}" fill="{color}" font-family="DejaVu Sans, sans-serif" font-weight="{weight}">{msg}</text>')

    def path(points, color, width=2, fill="none", extra=""):
        s = "M" + " L".join(f"{z.real:.2f} {z.imag:.2f}" for z in simplify(points))
        add(f'<path d="{s}" fill="{fill}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" {extra}/>')

    def dot(z, color, r=6):
        add(f'<circle cx="{z.real:.2f}" cy="{z.imag:.2f}" r="{r}" fill="{color}" stroke="#fff" stroke-width="2"/>')

    def disk(z):
        return 356+441j+248*z.conjugate()

    def zoom(z):
        return 774+590*(z.real*1e6+20)/25 + 1j*(646-410*z.imag*1e3)

    text(64, 49, "ERDŐS 1120    /    NOTE V", 18, teal, True)
    text(64, 102, "Where the shortest escape turns", 40, ink, True)
    text(1390, 100, "f(z) = (z² − 5z/3 + 1)(z² + 4z/5 + 1)²", 23, muted, False, "end")
    path([64+129j,1394+129j], line)
    text(64, 171, "A    Unit disk", 21, ink, True)
    text(770, 171, "B    Near the origin", 21, ink, True)
    text(1364, 170, "Different axis scales", 17, muted, False, "end")

    add('<g clip-path="url(#disk)">')
    for loop in trace_level():
        outline = [disk(z) for z in loop]
        path(outline, teal, 2, pale)
    path([disk(.4-1j),disk(.4+1j)], muted, 1.7, extra='stroke-dasharray="4 7"')
    path([disk(0j),disk(p)], ink, 4)
    add('</g>')
    add(f'<circle cx="356" cy="441" r="248" fill="none" stroke="{ink}" stroke-width="2.2"/>')
    dot(disk(p),ink,7)
    dot(disk(0j),ink,7)
    path([316+179j,338+190j], muted, 1.3)
    text(313, 184, "p", 24, ink, True, "end")
    text(327, 447, "0", 22, ink, True, "end")
    text(263, 307, "|f| ≤ 1", 21, teal, True, "middle")
    text(472, 457, "x = 0.4", 17, muted)
    text(356, 730, "The vertical line blocks escape to the right.", 19, muted, False, "middle")
    add('<g clip-path="url(#zoom)">')
    curve = [zoom(edge(j*1e-6)+1j*j*1e-6) for j in range(-101,1102)]
    path(curve+[1366+194j,1366+688j], "none", 0, pale)
    for x in range(-20,6,5):
        path([zoom(x*1e-6-.0001j),zoom(x*1e-6+.0011j)], line, 1)
    for y in range(0,11,2):
        path([zoom(-.000020+1j*y*1e-4), zoom(.000005+1j*y*1e-4)], line, 1)
    path(curve, teal, 2.5)
    path([zoom(0j),zoom(p*.0011/v)], coral, 3.5, extra='stroke-dasharray="9 7"')
    arc = [zoom(edge(h*j/100)+1j*(h*j/100)) for j in range(101)]
    path(arc, ink, 6)
    path([zoom(q),zoom(q+(p-q)*(.0011-h)/(v-h))], ink, 4.5)
    dot(zoom(q), gold, 8)
    dot(zoom(0j),ink,7)
    add('</g>')
    add(f'<rect x="774" y="195" width="590" height="492" fill="none" stroke="{muted}" stroke-width="1.5"/>')
    for x in range(-20,6,5):
        text(f"{zoom(x*1e-6+0j).real:.1f}", 714, str(x).replace("-", "−"), 16, muted, False, "middle")
    for y in range(0,11,2):
        text(760, f"{zoom(1j*y*1e-4).imag+6:.1f}", f"{y/10:.1f}", 16, muted, False, "end")
    text(732, 210, "10³ y", 16, muted, False, "end")
    text(1397, 741, "10⁶ x", 16, muted, False, "end")
    text(808, 537, "|f| > 1", 19, muted, True)
    text(1284, 288, "|f| ≤ 1", 19, teal, True, "middle")
    text(1168, 427, "q", 21, gold, True)
    text(1263, 644, "0", 21, ink, True)
    path([64+766j,1395+766j],line)
    path([67+810j,117+810j],ink,5)
    text(133,817,"Shortest path",20)
    path([343+810j,394+810j],coral,3.5,extra='stroke-dasharray="9 7"')
    text(411,817,"Straight radius",20)
    dot(642+810j,gold,8)
    text(661,817,"Tangency",20)
    text(1392,817,"L(f) = 1.00000002559340053841…",23,ink,True,"end")
    add('</svg>')
    Path(__file__).with_name("detour.svg").write_text("\n".join(xml)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
