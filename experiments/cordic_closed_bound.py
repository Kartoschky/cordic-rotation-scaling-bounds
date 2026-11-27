#!/usr/bin/env python3
"""Closed CORDIC weighted-bucket upper bound; standard-library only.
No enumeration of rotation profiles is used by closed_bound().
The optional --compare CSV is a reference from the earlier exact experiments.
"""
from fractions import Fraction
from math import comb, ceil
from pathlib import Path
import argparse
import csv


def closed_bound(n: int, m: int, p: int, b: int):
    if n < 1 or min(m, p, b) < 0:
        raise ValueError('Require n >= 1 and m,p,b >= 0')
    delta = Fraction(1, 2**b)
    k = int(3 * delta * 4**(n-1)) + 1
    cap = k * sum(comb(n+s-1, s) * 2**(m-s)
                  for s in range(m//3 + 1))
    total = comb(2*n+m, m)
    cap = min(cap, total)
    lattice = (int(2 * delta * 4**((n-1)*m)) + 1) * 2**m
    combined = min(cap, lattice)  # lattice needs exact-gain uniqueness (analytic BZ)
    return dict(n=n, m=m, p=p, b=b, K=k, closed_B=cap,
                closed_L=ceil(Fraction(2**p, cap)),
                combined_L=ceil(Fraction(2**p, combined)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--indices', type=int, default=16)
    parser.add_argument('--rotations', type=int, default=5)
    parser.add_argument('--precision', type=int, default=10)
    parser.add_argument('--gain-bits', type=int, default=32)
    parser.add_argument('--compare', type=Path)
    args = parser.parse_args()
    if args.compare:
        with args.compare.open(newline='') as f:
            rows = list(csv.DictReader(f))
        print('n,m,p,b,exact_B,closed_B,lattice_L,closed_L,combined_L,exact_L')
        for row in rows:
            n,m,p,b = (int(row[key]) for key in ('n','m','p','b'))
            result = closed_bound(n,m,p,b)
            exact_B = int(row['max_bucket_patterns'])
            assert exact_B <= result['closed_B'], (row, result)
            assert result['combined_L'] <= int(row['weighted_L'])
            print(n,m,p,b,exact_B,result['closed_B'],row['lattice_L'],
                  result['closed_L'],result['combined_L'],row['weighted_L'],sep=',')
        print(f'All {len(rows)} reference rows passed.')
    else:
        for key, value in closed_bound(args.indices,args.rotations,args.precision,args.gain_bits).items():
            print(f'{key}: {value}')

if __name__ == '__main__':
    main()
