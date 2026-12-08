"""Recompute the invariant bound from the published von Kaenel--Matschke text file."""
import re
import sys
from fractions import Fraction
from pathlib import Path

def check(lines):
    start = lines.index("# S = {2, 3}:") + 1
    stop = lines.index("# S = {2, 5}:", start)
    records = [re.fullmatch(r"\((-?\d+),\s*(-?\d+)\)", l.strip()) for l in lines[start:stop] if l.strip() and not l.strip().startswith("#")]
    assert len(records) == 752 and all(records)
    ratios = []
    for record in records:
        c4, c6 = map(int, record.groups())
        assert c6*c6 != c4**3
        ratios.append(Fraction(c4**3, c6*c6-c4**3))
    result = max(ratios)
    print("Curves:", len(records), "maximum positive ratio:", result)
    assert result == Fraction(67867385039, 3)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check(Path(sys.argv[1]).read_text().splitlines())
