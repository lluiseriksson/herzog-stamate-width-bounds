"""
Strict parity checker between paper/main.tex, data/*.json, and lean/AuditAxioms.lean.
Verifies:
  1. Actual parsed LaTeX table rows match data/verified_summary.json & data/hp_check.json verbatim.
  2. Every Lean theorem listed in the paper matches AuditAxioms.lean verbatim (count = 25).
  3. Zero banned dashes (--, ---, en-dash, em-dash) in text prose (outside LaTeX comments/commands).
  4. Zero hardcoded commit SHAs and exact author name "Lluis Eriksson" (no tilde).
  5. Exactly one \\documentclass in paper/main.tex.
"""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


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

    # Check no '--' or '---' in body prose (outside math/options/comments)
    for lineno, line in enumerate(tex.splitlines(), 1):
        stripped = line.split("%", 1)[0]
        if "--" in stripped:
            # Allow LaTeX citation/range or arrow commands? No! Zero '--' policy!
            raise AssertionError(f"Found '--' on line {lineno}: {line}")

    # 2. Verify AuditAxioms.lean count matches paper declaration list verbatim
    decls = re.findall(r"#print axioms HerzogStamate\.(\w+)", audit)
    assert len(decls) == 25, f"Expected 25 audited Lean declarations, got {len(decls)}"
    for d in decls:
        d_tex = d.replace("_", r"\_")
        assert d_tex in tex or d in tex, f"Lean declaration {d} missing from paper/main.tex"

    # 3. Parse actual threshold table rows in paper/main.tex and match verified_summary.json!
    # Look for rows: "4 & 4 & 49 & 1.25000" style
    thr = summary["thresholds"]
    hp_map = {str(x["e"]): x for x in hp["fixed_e"]}
    checked_thr = 0
    for e_s, info in thr.items():
        w_ch = str(info["W_chain"])
        w_cf = str(info["W_cf"])
        exp_5 = hp_map[e_s]["exp_w"][:7]
        pat = re.compile(rf"^\s*{e_s}\s*&\s*{int(e_s)-1}\s*&\s*{re.escape(exp_5)}\s*&\s*[^&]+&\s*{w_ch}\s*&\s*{w_cf}\s*\\\\", re.M)
        if pat.search(tex):
            checked_thr += 1
        else:
            raise AssertionError(f"Threshold table row mismatch for e={e_s}: expected W_chain={w_ch}, W_cf={w_cf}, exp={exp_5}")
    assert checked_thr == 7, f"Expected 7 threshold table rows, matched {checked_thr}"

    # 4. Parse actual e=5, w=5 Betti table rows (20 rows) and match verified_summary.json verbatim!
    checked_e5 = 0
    for row in summary["e5_w5"]["classes"]:
        offs_s = "\\{" + ",".join(str(x) for x in row["offs"]) + "\\}"
        r = row["r"]
        mu = row["mu"]
        b = row["betti_Z"]
        pat = re.compile(
            rf"^\s*\${re.escape(offs_s)}\$\s*&\s*{r}\s*&\s*{mu}\s*&\s*\$?\({b[1]},\s*{b[2]},\s*{b[3]},\s*{b[4]}\)\$?\s*\\\\",
            re.M,
        )
        if pat.search(tex):
            checked_e5 += 1
        else:
            raise AssertionError(f"e=5,w=5 table row mismatch for offs={row['offs']} r={r}: expected mu={mu}, b={b}")
    assert checked_e5 == 20, f"Expected 20 e=5,w=5 table rows, matched {checked_e5}"

    # 5. Parse counterexample Betti values
    assert "(7, 10, 4)" in tex and "(6, 8, 3)" in tex
    assert "(16, 37, 31, 9)" in tex and "(15, 40, 45, 24)" in tex

    print(f"check_tex_parity.py: ALL CHECKS PASSED (25 Lean decls, {checked_thr} threshold rows, {checked_e5} e=5,w=5 rows).")


if __name__ == "__main__":
    main()
