#!/usr/bin/env python3
"""Exact finite-dictionary lower bounds for approximate squared-gain labels."""
import csv
from fractions import Fraction
from math import prod, comb, ceil
from pathlib import Path
from cordic_demo import profiles, gain_squared, experiment


def bucket_bound(n, m, p, b):
    delta = Fraction(1, 2**b)
    W = (n-1)*m
    rows = sorted((gain_squared(c), prod(x+1 for x in c)) for c in profiles(n,m))
    assert len(rows) == comb(n+m,m)
    assert len({g for g,w in rows}) == len(rows)
    left = running = count = weight = 0
    for right, (g,w) in enumerate(rows):
        running += w
        while g-rows[left][0] > 2*delta:
            running -= rows[left][1]
            left += 1
        count = max(count, right-left+1)
        weight = max(weight, running)
    K = int(2*delta*4**W)+1
    assert count <= K and weight <= count*2**m
    return dict(n=n,m=m,p=p,b=b,W=W,profiles=len(rows),K=K,
                max_bucket_profiles=count,max_bucket_patterns=weight,
                lattice_L=ceil(Fraction(2**p,K*2**m)),
                count_L=ceil(Fraction(2**p,count*2**m)),
                weighted_L=ceil(Fraction(2**p,weight)))


def main():
    rows=[]
    for n,m,p in [(8,4,8),(16,4,8),(16,5,10)]:
        status=experiment(n,m,p)['certified_cover']
        print(f'n={n}, m={m}, p={p}, unrestricted coverage: {status}')
        for b in (8,12,16,24,32,48,64):
            r=bucket_bound(n,m,p,b); r['unrestricted_cover']=status; rows.append(r)
            print('b={b:2d} max profiles={max_bucket_profiles:4d} max patterns={max_bucket_patterns:5d} L lattice/count/weighted={lattice_L}/{count_L}/{weighted_L}'.format(**r))
    with Path(__file__).with_name('bucket_results.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)

if __name__=='__main__': main()
