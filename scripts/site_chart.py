"""Draw docs/site-ap.svg for the website: a_p of y^2 = x^3 - 432 for primes up to 400, standard library only.

    python3 scripts/site_chart.py

Same counts as scripts/ap_chart.py. Filled dots are primes p = 2 mod 3, where Lean proves a_p = 0.
"""
from math import isqrt, sqrt
from pathlib import Path

BOUND, W, H, X0, X1, Y0 = 400, 640, 470, 52, 625, 205


def a_p(p):
    roots = [0] * p
    for y in range(p):
        roots[y * y % p] += 1
    return p - sum(roots[(x * x * x - 432) % p] for x in range(p))


assert [a_p(p) for p in (5, 7, 13, 19, 31)] == [0, -1, 5, -7, -4]
primes = [p for p in range(5, BOUND) if all(p % d for d in range(2, isqrt(p) + 1))]
points = {p: a_p(p) for p in primes}
assert all(v == 0 for p, v in points.items() if p % 3 == 2)
fx = lambda p: X0 + (X1 - X0) * p / BOUND
fy = lambda v: Y0 - 4.6 * v
out = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" '
       'aria-label="a_p against p for primes up to 400" font-family="Georgia, \'Times New Roman\', serif" fill="#1a1a1a">',
       f'<rect width="{W}" height="{H}" fill="#ffffff"/>']
for v in (-40, -20, 0, 20, 40):
    out.append(f'<path d="M{X0} {fy(v):.1f} H{X1}" stroke="#d6d6d6"/><text x="{X0 - 8}" y="{fy(v) + 7:.1f}" text-anchor="end" font-size="20">{v}</text>'.replace(">-", ">−"))
for p in (100, 200, 300, 400):
    out.append(f'<text x="{fx(p) - (14 if p == 400 else 0):.1f}" y="418" text-anchor="middle" font-size="20">{p}</text>')
for s in (1, -1):
    out.append('<path d="M' + " L".join(f"{fx(p):.1f} {fy(s * 2 * sqrt(p)):.1f}" for p in range(0, BOUND + 1, 8)) + '" fill="none" stroke="#8a8a8a" stroke-width="2" stroke-dasharray="6 5"/>')
for p, v in points.items():
    out.append(f'<circle cx="{fx(p):.1f}" cy="{fy(v):.1f}" r="5" ' + ('fill="#1a1a1a"/>' if p % 3 == 2 else 'fill="#ffffff" stroke="#0072B2" stroke-width="2.5"/>'))
out += ['<circle cx="62" cy="449" r="6" fill="#1a1a1a"/><text x="76" y="456" font-size="19">proved zero</text>',
        '<circle cx="222" cy="449" r="6" fill="#ffffff" stroke="#0072B2" stroke-width="2.5"/><text x="236" y="456" font-size="19">counted</text>',
        '<path d="M340 449 H374" stroke="#8a8a8a" stroke-width="2" stroke-dasharray="6 5"/><text x="384" y="456" font-size="19">Hasse bound, 2√p</text>', "</svg>"]
Path(__file__).resolve().parent.parent.joinpath("docs/site-ap.svg").write_text("\n".join(out) + "\n")
