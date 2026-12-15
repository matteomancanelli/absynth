"""A tiny dependency-free log-log line plotter that emits standalone SVG.

Only what the scaling benchmark needs: a handful of series on shared log10 axes,
decade gridlines, markers, and a legend. Not a general plotting library."""
from __future__ import annotations
import math
from typing import List, Sequence, Tuple

# (label, xs, ys, color, dashed)
Series = Tuple[str, Sequence[float], Sequence[float], str, bool]


def _nice_log_bounds(vals):
    lo = math.floor(math.log10(min(vals)))
    hi = math.ceil(math.log10(max(vals)))
    return lo, hi


def loglog(path: str, series: List[Series], xlabel: str, ylabel: str, title: str,
           W: int = 720, H: int = 480, pad: int = 70) -> None:
    xs_all = [x for _, xs, _, _, _ in series for x in xs]
    ys_all = [y for _, _, ys, _, _ in series for y in ys]
    xlo, xhi = _nice_log_bounds(xs_all)
    ylo, yhi = _nice_log_bounds(ys_all)

    def px(x):
        return pad + (math.log10(x) - xlo) / (xhi - xlo) * (W - 2 * pad)

    def py(y):
        return H - pad - (math.log10(y) - ylo) / (yhi - ylo) * (H - 2 * pad)

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
           f'viewBox="0 0 {W} {H}" font-family="Helvetica,Arial,sans-serif">']
    out.append(f'<rect width="{W}" height="{H}" fill="white"/>')
    out.append(f'<text x="{W/2}" y="26" text-anchor="middle" font-size="16" '
               f'font-weight="bold">{title}</text>')

    # gridlines + ticks
    for e in range(xlo, xhi + 1):
        X = px(10 ** e)
        out.append(f'<line x1="{X:.1f}" y1="{pad}" x2="{X:.1f}" y2="{H-pad}" '
                   f'stroke="#eee"/>')
        out.append(f'<text x="{X:.1f}" y="{H-pad+18}" text-anchor="middle" '
                   f'font-size="11" fill="#555">10^{e}</text>')
    for e in range(ylo, yhi + 1):
        Y = py(10 ** e)
        out.append(f'<line x1="{pad}" y1="{Y:.1f}" x2="{W-pad}" y2="{Y:.1f}" '
                   f'stroke="#eee"/>')
        out.append(f'<text x="{pad-8}" y="{Y+4:.1f}" text-anchor="end" '
                   f'font-size="11" fill="#555">10^{e}</text>')

    # axes
    out.append(f'<rect x="{pad}" y="{pad}" width="{W-2*pad}" height="{H-2*pad}" '
               f'fill="none" stroke="#333"/>')
    out.append(f'<text x="{W/2}" y="{H-18}" text-anchor="middle" font-size="13">{xlabel}</text>')
    out.append(f'<text x="18" y="{H/2}" text-anchor="middle" font-size="13" '
               f'transform="rotate(-90 18 {H/2})">{ylabel}</text>')

    # series
    for i, (label, xs, ys, color, dashed) in enumerate(series):
        pts = " ".join(f"{px(x):.1f},{py(y):.1f}" for x, y in zip(xs, ys))
        dash = ' stroke-dasharray="6 4"' if dashed else ""
        out.append(f'<polyline points="{pts}" fill="none" stroke="{color}" '
                   f'stroke-width="2"{dash}/>')
        if not dashed:
            for x, y in zip(xs, ys):
                out.append(f'<circle cx="{px(x):.1f}" cy="{py(y):.1f}" r="3.5" fill="{color}"/>')
        ly = pad + 18 + i * 20
        out.append(f'<line x1="{W-pad-150}" y1="{ly}" x2="{W-pad-125}" y2="{ly}" '
                   f'stroke="{color}" stroke-width="2"{dash}/>')
        out.append(f'<text x="{W-pad-120}" y="{ly+4}" font-size="12" fill="#222">{label}</text>')

    out.append('</svg>')
    with open(path, "w") as f:
        f.write("\n".join(out))
