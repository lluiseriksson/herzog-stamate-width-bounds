# Width Bounds for Betti Numbers of Numerical Semigroup Rings

**Author:** Lluis Eriksson

Self-contained resolution of the width-based Betti number bounds of Herzog and Stamate (*J. Algebra* 418, 2014, Conjecture 2.1) and Caviglia, Moscariello, and Sammartano (*Proc. Amer. Math. Soc.* 152, 2024, Conjecture 1.3, Theorem 1.4, Theorem 1.5 / Theorem 5.1) for numerical semigroup rings $R_\Gamma = \Bbbk[[\Gamma]]$ of width $w = w(\Gamma)$ and embedding dimension $e = e(\Gamma)$ over any field $\Bbbk$ of arbitrary characteristic.

## Main Results

1. **Master Simplicial-Holder Lemma, Exponent Bound, and Quadratic Refinement (Theorem 1.1):** Inductive simplicial constraints on the iterated hyperplane-section counts $M_k$ of any Artinian lexsegment ideal $L \subseteq \mathfrak{m}_S^2$ with $\operatorname{HS}(S/L, d) \le 1 + dw$, yielding $M_{n-1} \le C_n w^{H_{n-1}^{(2)}}$ ($H_{n-1}^{(2)} < 7/4 < 2$ uniformly in $n$) and the quadratic refinement $(2M_{n-1} - 2w + M_{n-2})^2 \le M_{n-2}((2w-3)^2 + M_{n-2} - 1)$.
2. **Uniform Quasi-Polynomial Bound (Theorem 1.2):** For every numerical semigroup $\Gamma$ with $w \ge 3$ and every $i \ge 1$, $b_i(R_\Gamma) \le \binom{w}{i} P(w)$ with $P(w) = \prod_{j=2}^w (j!\,w)^{1/(j-1)^2} < (3\mathfrak{e})^{\sqrt{2w}}$ and $\ln P(w) = \frac{1}{2}(\ln w)^2 + O(\ln w)$ (strict improvement over CMS Theorem 1.4 for all $1 \le i \le w$).
3. **Every Fixed Embedding Dimension $e \ge 4$ (Theorem 1.3):** $b_i(R_\Gamma) < i\binom{w+1}{i+1}$ for all $1 \le i \le e-1$ and all $w \ge W_{\mathrm{cf}}(e)$, with two-sided rationally certified $W_{\mathrm{cf}}(e)$ and capped inductive-chain $W_{\mathrm{chain}}(e)$ for $e = 4, \ldots, 10$.
4. **Complete Unconditional $e = 4$ Resolution (Theorem 1.4):** For every 4-generated $\Gamma$ ($w \ge 3$), $b_i(R_\Gamma) \le i\binom{w+1}{i+1}$ for all $i \ge 1$, with equality iff $w = 3$ and $m(\Gamma) \equiv 1 \pmod{3}$. Closes the open range $4 \le w \le 39$ in CMS Remark 5.2.
5. **Complete Unconditional $e = 5$ Resolution (Theorem 1.5):** For every 5-generated $\Gamma$ ($w \ge 4$), $b_i(R_\Gamma) \le i\binom{w+1}{i+1}$ for all $i \ge 1$, with equality iff $w = 4$ and $m(\Gamma) \equiv 1 \pmod{4}$. Includes a self-contained `degrevlex` and Koszul mapping-cone proof for $w = 5$ yielding $(b_1, b_2, b_3, b_4)(R_\Gamma) \le (12, 36, 24, 6) < (15, 40, 45, 24)$ for all $m \ge 6$.
6. **Three Sharp Lexsegment Counterexamples:** Explicit Artinian lexsegment ideals $L_{3,3}$ (`(7,10,4)`), $L_{4,4}$ (`(11,23,18,5)`), and $L_{4,5}$ (`(16,37,31,9)`).

## Repository Structure

- `paper/main.tex`: Self-contained `amsart` manuscript (source).
- `paper/main.pdf`: Compiled PDF (0 warnings, 0 overfull boxes).
- `scripts/verify_zero_float.py`: Exact integer/rational verifier (zero float literals, zero `float()`, zero transcendental `math` attrs; only `ast.Div` nodes are three `Path` joins and one `Fraction` division).
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check (display/sanity check only; not a proof step).
- `scripts/check_tex_parity.py`: Strict parity audit between `paper/main.tex`, `data/*.json`, and `lean/AuditAxioms.lean`.
- `data/e5_w5_certs.json`: Optional sharper `degrevlex` template certificates for $e = 5, w = 5$ (`(11, 24, 20, 6)`).
- `data/verified_summary.json`: Complete exact output of `verify_zero_float.py`.
- `data/hp_check.json`: Output of `hp_check.py`.
- `tests/test_all.py`: Adversarial `pytest` suite (`pytest -W error`).
- `lean/`: Pure-`Init` Lean 4.36.0 companion library (`warningAsError = true`, 25 audited declarations in `AuditAxioms.lean`, axioms within `{propext, Classical.choice, Quot.sound}`, re-checked with `leanchecker --fresh`).
- `SHA256SUMS`: LF-normalized SHA-256 checksums for all tracked deliverables.

## Reproducing

```bash
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -W error tests/test_all.py
python scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean
sha256sum -c SHA256SUMS
```

## License

MIT License (see `LICENSE`).
