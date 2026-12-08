"""Rebuild the factor records for all rows in the original i=3 computation."""
import json
from functools import lru_cache
from pathlib import Path
import verify_i3_round18 as v

rows = {}
original = v.components

@lru_cache(8192)
def record(x):
    powers = original(x)
    if x not in rows:
        rows[x] = sorted((int(p), int(e)) for p,e in v.factorint(x).items())
    return powers

if __name__ == "__main__":
    v.components = record
    v.main()
    Path(__file__).with_name("factors.json").write_text(json.dumps(rows, separators=(",", ":")))
