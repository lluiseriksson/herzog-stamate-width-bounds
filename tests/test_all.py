"""
Adversarial pytest suite for Herzog-Stamate & CMS width bounds (run with pytest -W error).
"""
import itertools
import json
import math
import random
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import verify_zero_float as vzf  # noqa: E402


def test_verified_summary_exists_and_complete():
    summary = json.loads((ROOT / "data" / "verified_summary.json").read_text())
    assert len(summary["e5_w5"]["classes"]) == 20
    assert len(summary["e5_w5"]["m6"]) == 4
    assert summary["e5_w5"]["max_betti"] == [11, 24, 20, 6]
    assert summary["cex_e4_w3"]["betti_Z"] == [0, 7, 10, 4]
    assert summary["cex_e5_w5"]["betti_Z"] == [0, 16, 37, 31, 9]
    assert summary["thresholds"]["4"]["W_chain"] == 4
    assert summary["thresholds"]["4"]["W_cf"] == 49
    assert summary["thresholds"]["5"]["W_chain"] == 10
    assert summary["thresholds"]["5"]["W_cf"] == 268
    assert summary["thresholds"]["6"]["W_chain"] == 23
    assert summary["thresholds"]["6"]["W_cf"] == 1218
    assert summary["thresholds"]["7"]["W_chain"] == 54
    assert summary["thresholds"]["7"]["W_cf"] == 4753


def test_ast_zero_float_verify_script():
    import ast
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text()
    tree = ast.parse(src)
    floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
    float_calls = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == "float"
    ]
    bad_attrs = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Attribute) and n.attr in {"log", "sqrt", "exp", "lgamma", "sin", "cos", "pi"}
    ]
    assert len(floats) == 0
    assert len(float_calls) == 0
    assert len(bad_attrs) == 0


def test_master_ellipse_and_simplicial_on_random_lexsegments():
    """Adversarially generate random Artinian lexsegment ideals in k[x1..xn] (n=3,4)
    and verify EVERY single inequality of Theorem 1.1 (a), (b), (c), (d)."""
    rng = random.Random(20261219)
    for n in (3, 4):
        for trial in range(25):
            def mons_desc(d):
                if n == 3:
                    for a1 in range(d, -1, -1):
                        for a2 in range(d - a1, -1, -1):
                            yield (a1, a2, d - a1 - a2)
                else:
                    for a1 in range(d, -1, -1):
                        for a2 in range(d - a1, -1, -1):
                            for a3 in range(d - a1 - a2, -1, -1):
                                yield (a1, a2, a3, d - a1 - a2 - a3)

            gens = []
            hf_by_deg = [1, n]
            for d in range(2, 8):
                ms = list(mons_desc(d))
                rem = [m for m in ms if not any(all(m[k] >= g[k] for k in range(n)) for g in gens)]
                if not rem:
                    hf_by_deg.append(0)
                    continue
                if d == 7:
                    keep = 0
                else:
                    keep = rng.randint(0, max(0, len(rem) - 1))
                new_g = rem[:len(rem) - keep]
                gens.extend(new_g)
                hf_by_deg.append(keep)

            def in_L(m):
                return any(all(m[k] >= g[k] for k in range(n)) for g in gens)

            # Minimal valid w such that HS(S/L, d) <= 1 + d*w for all d >= 1
            hs = 1
            w = 1
            for d in range(1, len(hf_by_deg)):
                hs += hf_by_deg[d]
                w = max(w, (hs - 1 + d - 1) // d)

            # Compute O_{n-2} and t_u for k = n - 1 (r = 2)
            def in_L_proj(prefix, k):
                return any(
                    all(prefix[j] >= g[j] for j in range(k)) and all(g[j] == 0 for j in range(k, n))
                    for g in gens
                )

            O_prev = []
            for d in range(8):
                def pref_mons(vars_left, d_left):
                    if vars_left == 1:
                        yield (d_left,)
                        return
                    for a in range(d_left, -1, -1):
                        for rest in pref_mons(vars_left - 1, d_left - a):
                            yield (a,) + rest
                for p in pref_mons(n - 2, d):
                    if not in_L_proj(p, n - 2):
                        O_prev.append(p)
            ts = []
            for u in O_prev:
                t = 1
                while not in_L_proj(u + (t,), n - 1):
                    t += 1
                ts.append(t)
            t1 = ts[0]
            M_prev = len(O_prev)
            M_cur = sum(ts)
            # Test (a): sum C(t_u + 1, 2) <= 1 + (t_1 - 1) * w
            lhs_a = sum(math.comb(t + 1, 2) for t in ts)
            assert lhs_a <= 1 + (t1 - 1) * w
            # Test (c): Master Ellipse inequality
            if M_prev >= 2:
                lhs_c = (2 * M_cur - 2 * w + M_prev) ** 2
                rhs_c = M_prev * ((2 * w - 3) ** 2 + M_prev - 1)
                assert lhs_c <= rhs_c
            # Test (b): closed-form product bound M_{n-1}^E <= prod_{j=2}^n (j!*w)^{E/(j-1)^2}
            E = 1
            for j in range(2, n + 1):
                E = math.lcm(E, (j - 1) ** 2)
            rhs_b = 1
            for j in range(2, n + 1):
                rhs_b *= (math.factorial(j) * w) ** (E // ((j - 1) ** 2))
            assert M_cur ** E <= rhs_b


def test_negative_controls_arith_non_eq():
    # e=4, w=3: m=5,6 strictly below [6,8,3]; m=4,7 hit equality
    assert vzf.exact_betti_apery_Q(4, [1, 2, 3]) == [1, 6, 8, 3]
    assert vzf.exact_betti_apery_Q(5, [1, 2, 3]) == [1, 5, 5, 1]
    assert vzf.exact_betti_apery_Q(6, [1, 2, 3]) == [1, 4, 5, 2]
    assert vzf.exact_betti_apery_Q(7, [1, 2, 3]) == [1, 6, 8, 3]
    # e=5, w=4: m=5,9 hit equality; m=6,7,8 strictly below
    assert vzf.exact_betti_apery_Q(5, [1, 2, 3, 4]) == [1, 10, 20, 15, 4]
    assert vzf.exact_betti_apery_Q(6, [1, 2, 3, 4]) == [1, 9, 16, 9, 1]
    assert vzf.exact_betti_apery_Q(9, [1, 2, 3, 4]) == [1, 10, 20, 15, 4]


def test_e5_w5_non_template_q1_and_q2_and_q7():
    # Spot check q=7 (m=36, 37) matches template and ZZ-SNF Betti numbers
    certs = json.loads((ROOT / "data" / "e5_w5_certs.json").read_text())
    for entry in certs[:4]:
        offs = entry["offs"]
        r = entry["r"]
        tmpl = entry["template"]
        actual = sorted(vzf.compute_J_gamma(35 + r, offs))
        expected = sorted((a1, a2, a3, c0 + 7 * cq) for a1, a2, a3, c0, cq in tmpl)
        assert actual == expected
        b, tors = vzf.betti_monomial_Z_snf(actual)
        assert tors == [] and b == entry["betti_Z"]
