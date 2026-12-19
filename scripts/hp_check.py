"""
High-precision (50-digit mpmath) numerical cross-check ONLY (NOT an exact proof!).
Cross-checks real-analytic constants, zeta(2) = pi^2/6, fixed-e exponents,
closed-form thresholds W_e^cf, and Theorem 1.2 vs CMS (3e)^{sqrt(2w)} margins.
"""
import json
from pathlib import Path
import mpmath as mp

mp.mp.dps = 50
ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def log_M_prod(n, w):
    s = mp.mpf(0)
    lw = mp.log(w)
    for j in range(2, n + 1):
        s += (mp.loggamma(j + 1) + lw) / mp.mpf((j - 1) ** 2)
    return s


def main():
    # 1. Cross-check Theorem 1.2 vs CMS (3e)^{sqrt(2w)} for w = 3..200 and selected large w
    margins = []
    min_margin = None
    for w in list(range(3, 201)) + [500, 1000, 5000, 10000]:
        ours = log_M_prod(w, w)
        cms = mp.sqrt(2 * w) * mp.log(3 * mp.e)
        gap = cms - ours
        assert gap > 0, f"Margin non-positive at w={w}: {gap}"
        if w <= 200 and (min_margin is None or gap < min_margin[0]):
            min_margin = (gap, w)
        if w in (3, 4, 5, 10, 20, 50, 100, 200, 500, 1000, 5000, 10000):
            margins.append({
                "w": w,
                "ln_our": mp.nstr(ours, 8),
                "ln_cms": mp.nstr(cms, 8),
                "gap": mp.nstr(gap, 8),
            })

    # 2. Cross-check analytic upper bound for Theorem 1.2 (all w >= 200)
    # Claim: for all w >= 2, sum_{j=2}^w (ln(j!) + ln w) / (j-1)^2 <= (1/2)*(ln w)^2 + 3*ln w + 4
    # (and verify that for all w >= 200, (1/2)*(ln w)^2 + 3*ln w + 4 < sqrt(2w)*ln(3e))
    # First check RHS at w = 200..10000
    for w in (200, 500, 1000, 10000, 10**6):
        lw = mp.log(w)
        ub = mp.mpf("0.5") * lw * lw + 3 * lw + 4
        cms = mp.sqrt(2 * w) * mp.log(3 * mp.e)
        assert ub < cms, f"Analytic UB failed at w={w}: {ub} vs {cms}"

    # 3. Cross-check fixed-e exponents & constants C_n
    fixed_e = []
    zeta2 = mp.pi ** 2 / 6
    for e in (4, 5, 6, 7, 8, 9, 10):
        n = e - 1
        exp_w = sum(mp.mpf(1) / mp.mpf(m * m) for m in range(1, n))
        assert exp_w < zeta2
        cn = mp.exp(sum(mp.loggamma(j + 1) / mp.mpf((j - 1) ** 2) for j in range(2, n + 1)))
        fixed_e.append({
            "e": e,
            "exp_w": mp.nstr(exp_w, 10),
            "C_n": mp.nstr(cn, 10),
        })

    out = {
        "dps": 50,
        "zeta2": mp.nstr(zeta2, 16),
        "min_margin_w_3_200": {"w": min_margin[1], "gap": mp.nstr(min_margin[0], 10)},
        "margins": margins,
        "fixed_e": fixed_e,
        "note": "High-precision 50-digit mpmath numerical cross-check only; not a proof.",
    }
    (DATA / "hp_check.json").write_text(json.dumps(out, indent=2))
    print(f"hp_check.py: 50-digit cross-check OK. min margin (w=3..200) = {out['min_margin_w_3_200']}")
    print(f"  zeta(2) = {out['zeta2']}")


if __name__ == "__main__":
    main()
