#!/usr/bin/env python3
"""Regenerate the experiment tables and run the exact comparison assertions."""
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1] / 'experiments'
for args, log in [(['cordic_demo.py', '--csv', 'results.csv'], 'run.log'),
                  (['gain_buckets.py'], 'bucket_run.log'),
                  (['cordic_closed_bound.py', '--compare', 'bucket_results.csv'], 'comparison_run.txt')]:
    run = subprocess.run([sys.executable, *args], cwd=root, check=True, capture_output=True, text=True)
    (root / log).write_text(run.stdout, encoding='utf-8')
    print(run.stdout, end='')
