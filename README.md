# Herzog-Stamate and Caviglia-Moscariello-Sammartano Width Bounds for Numerical Semigroup Rings

**Author:** Lluis Eriksson

Exact resolution of the width-based Betti number bounds of Herzog and Stamate (*J. Algebra* 418, 2014) and Caviglia, Moscariello, and Sammartano (*Proc. Amer. Math. Soc.* 152, 2024) for numerical semigroup rings $R_\Gamma = \Bbbk[[\Gamma]]$ of width $w = w(\Gamma)$ and embedding dimension $e = e(\Gamma)$ over any field $\Bbbk$ of arbitrary characteristic.

## Main Results

1. **Master Simplicial-Holder Lemma and Master Ellipse (Theorem 1.1):** Sharp inductive constraints on the iterated hyperplane-section counts $M_k$ of any Artinian lexsegment ideal $L \subseteq \mathfrak{m}_S^2$ with $\operatorname{HS}(S/L, d) \le 1 + dw$, yielding the convergent $\zeta(2)$ exponent bound $M_{n-1} \le \prod_{j=2}^n (j!\,w)^{1/(j-1)^2}$ and the sharp quadratic ellipse refinement $(2M_{n-1} - 2w + M_{n-2})^2 \le M_{n-2}((2w-3)^2 + M_{n-2} - 1)$.
2. **Uniform Quasi-Polynomial Bound (Theorem 1.2):** For every numerical semigroup $\Gamma$ with $w = w(\Gamma) \ge 3$ and every $i \ge 1$,
   $$b_i(R_\Gamma) \le \binom{w}{i} \prod_{j=2}^{w} (j!\,w)^{\frac{1}{(j-1)^2}} < \binom{w}{i}(3\mathfrak{e})^{\sqrt{2w}},$$
   strictly improving Caviglia-Moscariello-Sammartano Theorem 1.4 for all $w \ge 3$ (minimum log margin $2.551758689$ at $w = 5$; at $w = 10000$, $\ln$ is $51.581$ versus $296.789$).
3. **Every Fixed Embedding Dimension $e \ge 4$ (Theorem 1.3):** $b_i(R_\Gamma) \le i\binom{w+1}{i+1}$ for all $w \ge W_e$, with explicit verified chain and closed-form thresholds for $e = 4, \dots, 10$.
4. **Complete Unconditional $e = 4$ Resolution (Theorem 1.4):** For every 4-generated $\Gamma$ ($w \ge 3$), $b_i(R_\Gamma) \le i\binom{w+1}{i+1}$ for all $i \ge 1$, with equality if and only if $w = 3$ and $m(\Gamma) \equiv 1 \pmod{3}$. Closes the open gap $4 \le w \le 39$ in CMS Theorem 4.1, and identifies the sharp $w = 3$ Artinian lexsegment counterexample with Betti numbers $(7, 10, 4) > (6, 8, 3)$.
5. **Complete Unconditional $e = 5$ Resolution (Theorem 1.5):** For every 5-generated $\Gamma$ ($w \ge 4$), $b_i(R_\Gamma) \le i\binom{w+1}{i+1}$ for all $i \ge 1$, with equality if and only if $w = 4$ and $m(\Gamma) \equiv 1 \pmod{4}$. Identifies the sharp $w = 5$ Artinian lexsegment counterexample with Betti numbers $(16, 37, 31, 9)$ ($b_0 = 16 > 15$) and resolves all 20 arithmetic classes for $e = 5, w = 5$ via exact $\mathbb{Z}$-SNF torsion-free LCM-lattice certificates.

## Repository Structure

- `paper/main.tex`: Complete `amsart` manuscript (source).
- `paper/main.pdf`: Compiled PDF (0 warnings).
- `scripts/verify_zero_float.py`: Exact integer/rational verifier (AST zero-float audit passed).
- `scripts/hp_check.py`: 50-digit `mpmath` numerical cross-check (cross-check only; not a proof).
- `scripts/check_tex_parity.py`: Strict parity audit between `paper/main.tex`, `data/*.json`, and `lean/AuditAxioms.lean`.
- `data/e5_w5_certs.json`: Exact symbolic-in-$q$ generator templates and homogeneous tangent-cone witnesses for all 20 classes of $e = 5, w = 5$.
- `data/verified_summary.json`: Complete exact output of `verify_zero_float.py`.
- `data/hp_check.json`: Output of `hp_check.py`.
- `tests/test_all.py`: Adversarial `pytest` suite (`pytest -W error`).
- `lean/`: Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`), 25 audited declarations in `AuditAxioms.lean`, verified with `leanchecker --fresh`.
- `SHA256SUMS`: LF-normalized SHA-256 checksums for all tracked deliverables.

## Verification Layers

1. **Analytical proofs** (in `paper/main.tex`): Master Simplicial-Holder Lemma, $\zeta(2)$ and Master Ellipse inequalities, asymptotic inequality in Theorem 1.2 for $w \ge 16$, monotonicity of closed-form thresholds in Theorem 1.3 for $w \ge 15$, equality and strictness for arithmetic sequences $\langle m, m+1, \dots, m+w \rangle$ via free $\Bbbk[y_w]$-module structure and LCM-lattice invariance, and the $q \ge 3$ LCM-lattice invariance reduction for $e = 5, w = 5$.
2. **Exact integer/rational scripts** (`scripts/verify_zero_float.py`, AST `(0, 0, 0)`): Finite base cases for Theorem 1.2 ($3 \le w \le 16$), all 7 threshold pairs $(W_{\mathrm{chain}}, W_{\mathrm{cf}})$ for $e = 4, \dots, 10$ verified across their full ranges up to $W_{\mathrm{cf}}$, exhaustive DFS for $e = 5, 6 \le w \le 10$, exact $\mathbb{Z}$-SNF torsion-free Betti numbers for the 20 classes of $e = 5, w = 5$ (plus small multiplicities $m = 6, \dots, 15$), exact $\mathbb{Z}$-SNF for $J_{w,r}(1)$ ($w = 3, 4$), and both sharp Artinian lexsegment counterexamples.
3. **High-precision numerical cross-check** (`scripts/hp_check.py`, 50-dps `mpmath`): Independent numerical sanity check of $\zeta(2)$, asymptotic margins, and constants $C_n$; not used as a proof step.
4. **Formal verification** (`lean/`): Pure-`Init` Lean 4.36.0 formalization (25 declarations in `AuditAxioms.lean`, axioms within `{propext, Classical.choice, Quot.sound}`, checked with `leanchecker --fresh`).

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
