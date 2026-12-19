"""Parse Table 1 rows directly from paper/main.tex and assert exact parity
with verify/results.json (zero hardcoded mirrors)."""

from __future__ import annotations

import json
import re
from pathlib import Path


def normalize_name(tex_name: str) -> str:
    s = tex_name.strip().replace("$", "").replace("{", "").replace("}", "").replace("+", "+")
    s = s.replace("\\sqcup", "+").replace(" ", "").replace("_", "").replace(",", "")
    s = s.replace("e", "chord") if s == "C6+e" else s
    s = s.replace("v", "iso") if s == "K2+v" else s
    return s


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    results = json.loads((root / "verify" / "results.json").read_text(encoding="utf-8"))
    by_key = {(c["name"], c["k"]): c for c in results["cases"]}

    tex = (root / "paper" / "main.tex").read_text(encoding="utf-8")
    m = re.search(r"% PARITY_TABLE_START(.*?)% PARITY_TABLE_END", tex, re.S)
    assert m is not None, "Missing PARITY_TABLE markers in paper/main.tex"

    rows = []
    for line in m.group(1).splitlines():
        line = line.strip()
        if not line or line.startswith("%") or line.startswith("\\"):
            continue
        if "&" not in line:
            continue
        raw = line.replace("\\\\", "").strip()
        parts = [p.strip() for p in raw.split("&")]
        if len(parts) != 9:
            continue
        gname = normalize_name(parts[0])
        n = int(parts[1])
        edges = int(parts[2])
        k = int(parts[3])
        mu = int(parts[4])
        spaces = int(parts[5])
        min_dim = int(parts[6])
        box_cnt = int(parts[7])
        konig = int(parts[8])

        assert (gname, k) in by_key, f"Unexpected table row key {(gname, k)}"
        ref = by_key[(gname, k)]
        assert n == ref["n"], f"n mismatch {gname} k={k}"
        assert edges == ref["edges"], f"edges mismatch {gname} k={k}"
        assert mu == ref["mu_Ik"], f"mu mismatch {gname} k={k}"
        assert spaces == ref["num_spaces"], f"spaces mismatch {gname} k={k}"
        assert min_dim == ref["min_dim"], f"min_dim mismatch {gname} k={k}"
        assert box_cnt == ref["box_count"], f"box_count mismatch {gname} k={k}"
        assert konig == ref["konig_checked"], f"konig mismatch {gname} k={k}"
        rows.append((gname, k))

    assert len(rows) == len(by_key), f"Row count mismatch: {len(rows)} vs {len(by_key)}"
    print(f"TEX PARITY OK: {len(rows)}/{len(by_key)} Table 1 rows match verify/results.json exactly.")


if __name__ == "__main__":
    main()
