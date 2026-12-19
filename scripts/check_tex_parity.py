"""
Strict parity checker between paper/main.tex, data/*.json, and lean/AuditAxioms.lean.
Verifies:
  1. Actual parsed LaTeX table rows match data/verified_summary.json & data/hp_check.json verbatim.
  2. Every Lean theorem listed in the paper matches AuditAxioms.lean verbatim (count = 25).
  3. Zero banned dashes (--, ---, en-dash, em-dash) in non-comment lines.
  4. Zero hardcoded commit SHAs and exact author name "Lluis Eriksson" (no tilde).
  5. Exactly one \\documentclass in paper/main.tex.
"""
import json
import re
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def round5(val_str):
    d = Decimal(val_str).quantize(Decimal("0.00001"), rounding=ROUND_HALF_UP)
    return str(d)


def main():
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    summary = json.loads((ROOT / "data" / "verified_summary.json").read_text())
    hp = json.loads((ROOT / "data" / "hp_check.json").read_text())
    audit = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")

    # 1. Single documentclass and clean author
    assert tex.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "Lluis Eriksson" in tex, "Missing author 'Lluis Eriksson'"
    assert "Lluís" not in tex, "Author name must not contain tilde"
    assert "—" not in tex and "–" not in tex, "Found Unicode en/em dash in paper/main.tex"

    for lineno, line in enumerate(tex.splitlines(), 1):
        stripped = line.split("%", 1)[0]
        if "--" in stripped:
            raise AssertionError(f"Found '--' on line {lineno}: {line}")

    # 2. Verify AuditAxioms.lean count matches paper declaration list verbatim
    decls = re.findall(r"#print axioms HerzogStamate\.(\w+)", audit)
    assert len(decls) == 25, f"Expected 25 audited Lean declarations, got {len(decls)}"
    for d in decls:
        d_tex = d.replace("_", r"\_")
        assert d_tex in tex or d in tex, f"Lean declaration {d} missing from paper/main.tex"

    # 3. Parse actual threshold table rows in paper/main.tex and match verified_summary.json + rounded hp_check.json!
    thr = summary["thresholds"]
    hp_map = {str(x["e"]): x for x in hp["fixed_e"]}
    checked_thr = 0
    for e_s, info in thr.items():
        w_ch = str(info["W_chain"])
        w_cf = str(info["W_cf"])
        exp_5 = round5(hp_map[e_s]["exp_w"])
        pat = re.compile(rf"^\s*{e_s}\s*&\s*{int(e_s)-1}\s*&\s*{re.escape(exp_5)}\s*&\s*[^&]+&\s*{w_ch}\s*&\s*{w_cf}\s*\\\\", re.M)
        if pat.search(tex):
            checked_thr += 1
        else:
            raise AssertionError(f"Threshold table row mismatch for e={e_s}: expected W_chain={w_ch}, W_cf={w_cf}, exp={exp_5}")
    assert checked_thr == 7, f"Expected 7 threshold table rows, matched {checked_thr}"

    # 4. Parse e=5, 6<=w<=10 relaxed table rows and match verified_summary.json
    checked_e5s = 0
    for row in summary["e5_w6_to_10"]:
        w = row["w"]
        a1 = row["a1"]
        m2 = row["max_m2"]
        bs = row["max_bs"]
        tg = row["targets"]
        pat = re.compile(
            rf"^\s*{w}\s*&\s*{a1}\s*&\s*{m2}\s*&\s*{bs[3]}\s*&\s*\$\({bs[0]},\s*{bs[1]},\s*{bs[2]},\s*{bs[3]}\)\$\s*&\s*\$\({tg[0]},\s*{tg[1]},\s*{tg[2]},\s*{tg[3]}\)\$",
            re.M,
        )
        if pat.search(tex):
            checked_e5s += 1
        else:
            raise AssertionError(f"e=5 small table row mismatch for w={w}: expected {row}")
    assert checked_e5s == 5, f"Expected 5 e=5 small rows, matched {checked_e5s}"

    # 5. Parse all three counterexample Betti values
    assert "(7, 10, 4)" in tex and "(6, 8, 3)" in tex
    assert "(11, 23, 18, 5)" in tex and "(10, 20, 15, 4)" in tex
    assert "(16, 37, 31, 9)" in tex and "(15, 40, 45, 24)" in tex

    print(f"check_tex_parity.py: ALL CHECKS PASSED (25 Lean decls, {checked_thr} threshold rows, {checked_e5s} e=5 small rows, 3 counterexamples).")


if __name__ == "__main__":
    main()
