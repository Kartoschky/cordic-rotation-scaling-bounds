#!/usr/bin/env python3
"""Exact squared-gain enumeration; floating-point angular coverage diagnostics."""
import argparse
import csv
import itertools
import math
from fractions import Fraction
from pathlib import Path


def profiles(n, m):
    """All multiplicity vectors of length n with sum <= m, once each."""
    if n == 0:
        yield ()
    else:
        for c in range(m + 1):
            for tail in profiles(n - 1, m - c):
                yield (c,) + tail


def gain_squared(c):
    g = Fraction(1)
    for i, count in enumerate(c):
        g *= Fraction(4**i + 1, 4**i)**count
    return g


def angles(c):
    """Angles for all sign-count patterns; not all ordered schedules."""
    alpha = [math.atan(2.0**(-i)) for i in range(len(c))]
    for k in itertools.product(*(range(ci + 1) for ci in c)):
        yield math.fsum((2*ki-ci)*ai for ki, ci, ai in zip(k,c,alpha))


def covering_radius(values, lo=-1.0, hi=1.0):
    """Worst nearest-angle error on [lo, hi], up to float rounding."""
    xs = sorted(set(values))
    if not xs:
        return math.inf
    r = max(min(abs(x-lo) for x in xs), min(abs(x-hi) for x in xs))
    for a,b in zip(xs,xs[1:]):
        if lo <= (a+b)/2 <= hi:
            r = max(r,(b-a)/2)
    return r


# Rigorous angle enclosures using alternating rational arctan series.
SCALE = 2**64


def atan_bounds(x, terms=40):
    assert 0 < x < 1 and terms % 2 == 0
    lo = sum(((-1)**k * x**(2*k+1) / (2*k+1)
              for k in range(terms)), Fraction(0))
    hi = lo + x**(2*terms+1)/(2*terms+1)
    return lo,hi


def alpha_intervals(n):
    out = []
    for i in range(n):
        if i == 0:  # atan(1) = atan(1/2) + atan(1/3)
            a,b = atan_bounds(Fraction(1,2))
            c,d = atan_bounds(Fraction(1,3))
            lo,hi = a+c,b+d
        else:
            lo,hi = atan_bounds(Fraction(1,2**i))
        out.append((math.floor(lo*SCALE),math.ceil(hi*SCALE)))
    return out


def angle_intervals(c, alphas):
    for k in itertools.product(*(range(ci+1) for ci in c)):
        lo=hi=0
        for ki,ci,(a,b) in zip(k,c,alphas):
            d=2*ki-ci
            lo += min(d*a,d*b)
            hi += max(d*a,d*b)
        yield lo,hi


def union_covers(intervals):
    end = -SCALE
    for lo,hi in sorted(intervals):
        if hi < end:
            continue
        if lo > end:
            return False
        end = max(end,hi)
        if end >= SCALE:
            return True
    return False


def certify(intervals,p):
    eps = SCALE//2**p
    # Inner intervals guarantee coverage regardless of exact angle in its enclosure.
    inner = [(hi-eps,lo+eps) for lo,hi in intervals if hi-lo <= 2*eps]
    if union_covers(inner):
        return 'YES'
    # Outer intervals contain all potentially covered points.
    if not union_covers([(lo-eps,hi+eps) for lo,hi in intervals]):
        return 'NO'
    return 'UNDECIDED'


def experiment(n,m,p):
    seen = {}
    all_angles = []
    intervals = []
    alphas = alpha_intervals(n)
    patterns = 0
    best_fixed = math.inf
    for c in profiles(n,m):
        g = gain_squared(c)
        assert g not in seen, (c,seen.get(g),g)
        seen[g] = c
        a = list(angles(c))
        count = math.prod(ci+1 for ci in c)
        assert len(a) == count <= 2**sum(c) <= 2**m
        intervals.extend(angle_intervals(c,alphas))
        patterns += count
        all_angles.extend(a)
        best_fixed = min(best_fixed, covering_radius(a))
    L = len(seen)
    assert L == math.comb(n+m,m)
    assert patterns <= L*2**m
    radius = covering_radius(all_angles)
    eps = 2.0**(-p)
    covers = radius <= eps
    # If the numerical coverage check is comfortably away from a boundary,
    # the necessary counting inequality should agree with it.
    if radius < eps-1e-12:
        assert L*2**m >= 2**p
    return dict(indices=n, rotations=m, p=p, gains=L, sign_patterns=patterns,
                min_gains=2**max(0,p-m), radius=radius,
                best_fixed_radius=best_fixed, numerical_cover=covers,
                certified_cover=certify(intervals,p))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--indices',type=int,default=8)
    ap.add_argument('--max-rotations',type=int,default=5)
    ap.add_argument('--precision',type=int,default=8)
    ap.add_argument('--csv',type=Path)
    a = ap.parse_args()
    if not (1 <= a.indices <= 20 and 0 <= a.max_rotations <= 12 and 1 <= a.precision <= 40):
        ap.error('use 1..20 indices, 0..12 rotations, 1..40 precision bits')
    if math.comb(a.indices+a.max_rotations,a.max_rotations)*2**a.max_rotations > 5_000_000:
        ap.error('enumeration too large; reduce indices or rotations')
    rows = [experiment(a.indices,m,a.precision) for m in range(a.max_rotations+1)]
    print('Exact gains and sign-pattern counts; angular radii are FLOAT diagnostics.')
    print(' m | gains | patterns | min gains | union radius | best fixed | covers | certified')
    for r in rows:
        print(f"{r['rotations']:2d} | {r['gains']:5d} | {r['sign_patterns']:8d} | {r['min_gains']:9d} | {r['radius']:.9f} | {r['best_fixed_radius']:.9f} | {r['numerical_cover']} | {r['certified_cover']}")
    if a.csv:
        with a.csv.open('w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=list(rows[0])); w.writeheader(); w.writerows(rows)
    assert all(r['certified_cover'] == 'UNDECIDED' or (r['certified_cover'] == 'YES') == r['numerical_cover'] for r in rows)
    print('PASS: no exact gain collisions; all combinatorial assertions passed.')

if __name__ == '__main__':
    main()
