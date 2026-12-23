"""Compare the r=1 Galerkin solution with the plotted points of N3, Fig. 1.

Python 3.10+, standard library only. This check accepts only the locked
2017 PDF. The positional argument selects an existing file. Nothing
is downloaded, rendered, extracted to disk, or copied into the repository.
The summary concerns the published drawing precision, not author code.

For h=delta the reflected boundary correction in (15) integrates to
zero on each boundary cell by antisymmetry. Each neighboring pair of
cells sees a triangle of area h^2/2. Counting both directions with
(27) gives stiffness 3/(2h). The pure Neumann problem has a free
constant. First-cell zero is inferred from the plotted endpoints
in Fig. 1, not asserted to be the mean constraint of Example 1.
"""

import argparse
from fractions import Fraction as R
import hashlib
import json
from pathlib import Path
import re
import zlib

SHA256 = "5d8632c6bf3f46f409dc0aca2122fc13286bd7673268cb716ecdda1967c64565"
NUM = r"([.\d-]+)"
MOVE = re.compile(r"1 0 0 1 " + NUM + " " + NUM + r" cm 0 0 m")
PAIR = re.compile(r"^" + NUM + " " + NUM + r" [ml]$", re.M)


def read_plot(pdf):
    """Read the vector marks on printed page 296 from this exact PDF."""
    raw = pdf.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError("Wrong PDF version. Expected the 2017 N3 source.")
    start = re.search(rb"\b157 0 obj\b.*?\bstream\r?\n", raw, re.S).end()
    stream = zlib.decompress(raw[start:raw.index(b"endstream", start)]).decode("latin-1")
    if "(296)Tj" not in stream:
        raise ValueError("Unexpected PDF page")
    frame = re.search(r"^" + " ".join([NUM] * 4) + r" re$", stream, re.M)
    x0, y0, width, height = map(float, frame.groups())
    # Consecutive stroke and fill groups after the axes and labels.
    paints = list(re.finditer(r"^" + " ".join([NUM] * 4) + r" [Kk]$", stream, re.M))
    stars, dots, dashed = [
        stream[paints[i].end():paints[i + 1].start()] for i in (3, 4, 5)
    ]
    # Each star uses a stack of relative translations. Its fourth
    # segment is the horizontal diameter, with nominal width 3.5 pt.
    x = y = 0.0
    coarse = []
    for j, (dx, dy) in enumerate(MOVE.findall(stars)):
        x, y = x + float(dx), y + float(dy)
        if j % 4 == 3:
            coarse.append((x + 1.75, y))
    # Filled circles start at the rightmost point of their 1 pt diameter.
    medium = [(float(x) - 0.5, float(y)) for x, y in MOVE.findall(dots)]
    fine = [(float(x), float(y)) for x, y in PAIR.findall(dashed)]
    return (x0, y0, width, height), {16: coarse[::-1], 32: medium, 1024: fine}


def slope(x):
    return 2*x - 6*x**2 + 4*x**3


def solve(n):
    """Solve the anchored cell balances exactly, checking the last row."""
    h = R(1, n)
    load = [slope(i*h) - slope((i+1)*h) for i in range(n)]
    stiffness = 3 / (2*h)
    u = [R(0)]
    flux = R(0)
    for value in load[:-1]:
        flux += value
        u.append(u[-1] - flux / stiffness)
    if flux + load[-1] != 0:
        raise ArithmeticError("The last balance failed")
    for i in range(n):
        actual = stiffness * (2*u[i] - u[max(0, i-1)] - u[min(n-1, i+1)])
        x = (i + R(1, 2))*h
        closed = R(2, 3)*x**2*(1-x)**2 - h*h/3*(x-R(1, 2))**2 - h*h/12 + h**4/24
        if actual != load[i] or u[i] != closed:
            raise ArithmeticError("Discrete residual or polynomial identity failed")
    return u


def compare(frame, n, points):
    if len(points) != n:
        raise ValueError(f"Expected {n} marks, found {len(points)}")
    x0, y0, width, height = frame
    u = solve(n)
    dx = dy = 0.0
    for i, (xp, yp) in enumerate(points):
        dx = max(dx, abs(xp - (x0 + width * ((i + 0.5) / n))))
        dy = max(dy, abs(yp - (y0 + height * (float(u[i]) + 0.01) / 0.08)))
    # Coarse star centers are quantized to a half-point grid.
    # The other vectors use coordinates rounded to thousandths of a point.
    tolerance = 0.26 if n == 16 else 0.003
    return {
        "N": n, "compared": len(points), "peak": float(max(u)),
        "max_dx_pt": dx, "max_dy_pt": dy, "max_dy_data": dy * 0.08 / height,
        "tolerance_pt": tolerance, "within_drawing_precision": max(dx, dy) <= tolerance,
    }


def main():
    parser = argparse.ArgumentParser(description="Check N3, Example 3, Fig. 1")
    parser.add_argument("pdf", type=Path, help="2017 paper, original edition")
    args = parser.parse_args()
    if not args.pdf.is_file():
        parser.error("Supply the existing locked N3 PDF as the first argument")
    frame, rows = read_plot(args.pdf)
    report = [compare(frame, n, points) for n, points in rows.items()]
    print(json.dumps({"sha256": SHA256, "page": 296, "figure": 1,
                      "anchor": "first cell zero (inferred)", "rows": report}, indent=2))
    return 0 if all(r["within_drawing_precision"] for r in report) else 1


if __name__ == "__main__":
    raise SystemExit(main())
