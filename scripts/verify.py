#!/usr/bin/env python3
"""Compile the solution and reject warnings, missing audits or nonstandard axioms."""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
source = (ROOT / 'CordicFinal.lean').read_text(encoding='utf-8')
expected = {'CordicBound.' + name for name in re.findall(r'^#print axioms (\w+)\s*$', source, re.M)}
if len(expected) != 44:
    sys.exit(f'Expected 44 audit entries, found {len(expected)}')
if re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom|unsafe)\b', re.sub(r'/\-.*?\-/', '', source, flags=re.S)):
    sys.exit('Unexpected proof escape or axiom declaration in the solution source')
proc = subprocess.run(['lake', 'env', 'lean', 'CordicFinal.lean'], cwd=ROOT,
                      stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                      encoding='utf-8', errors='replace')
log = proc.stdout
print(log, end='')
(ROOT / 'verification' / 'lean-audit.log').write_text(log, encoding='utf-8')
if proc.returncode or re.search(r'\b(?:warning|error)(?:\([^)]*\))?:', log, re.I):
    sys.exit('Compilation failed or emitted warnings')
found = set()
for line in log.splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
    if match:
        name, values = match.groups()
        used = {x.strip() for x in values.split(',') if x.strip()}
        if not used <= ALLOWED:
            sys.exit(f'{name}: disallowed axioms {used - ALLOWED}')
        found.add(name)
    else:
        match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
        if match:
            found.add(match.group(1))
if found != expected:
    sys.exit(f'Audit mismatch: missing {expected - found}; unexpected {found - expected}')
print(f'PASS: {len(found)} declarations; no warnings; standard axioms only.')
