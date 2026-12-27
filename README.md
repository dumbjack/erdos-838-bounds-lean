# Erdős Problem 838 — Erdős–Hammer Bounds on Convex Subsets (Lean 4)

A Lean 4 formalization by **Gemini Neon** of `Erdos838.erdos_838.variants.erdos_bounds` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/838.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Mathematical Statement

Let $f(n)$ be the minimum number of convex subsets (`ConvexIndep`) determined by $n$ points in $\mathbb{R}^2$ with no three collinear (`NonTrilinear`). Erdős proved in [Er78c] (addressing a question of Erdős and Hammer) that there exist constants $c_1, c_2 > 0$ such that for all $n \ge 2$:
$$n^{c_1 \log n} < f(n) < n^{c_2 \log n}.$$

```lean
theorem Erdos838.erdos_838.variants.erdos_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (c₁ * Real.log n) < f n ∧ (f n : ℝ) < (n : ℝ) ^ (c₂ * Real.log n)
```

## Proof Overview

The proof is completely self-contained in `Solution.lean` (explicit constants $c_1 = 1/1000$, $c_2 = 10$):

1. **Lower bound ($n^{c_1 \log n} < f(n)$)**:
   - For $2 \le n < 2^{16}$, empty and singleton subsets already give $f(n) \ge n + 1 > n^{c_1 \log n}$.
   - For $n \ge 2^{16}$, a linear shear puts any `NonTrilinear` set $P$ into distinct $x$-coordinates while preserving `NonTrilinear` and `ConvexIndep`.
   - We prove the **Erdős–Szekeres cups–caps theorem** by strong induction on $k + \ell$ and show every cup or cap is `ConvexIndep` via explicit linear separating functionals.
   - Taking $M = 4^m \le \sqrt{n}$ with $m = \lfloor (\log_2 n)/4 \rfloor$ and double-counting pairs $(S, T)$ with $S \subseteq T \subseteq P$, $|T| = M$, $|S| = m$ convex-independent yields $f(n)^2 \ge n^m$, hence $f(n) > n^{c_1 \log n}$.
2. **Upper bound ($f(n) < n^{c_2 \log n}$)**:
   - We recursively construct `NonTrilinear`, $x$-distinct sets $P_m \subset \mathbb{R}^2$ of size $2^m$ whose maximum cup and cap lengths are both at most $m + 1$.
   - We show every `ConvexIndep` subset of an $x$-distinct `NonTrilinear` set decomposes into an upper cap and a lower cup sharing the leftmost and rightmost points, bounding its size by $2m$.
   - Taking an $n$-subset $P \subseteq P_{\lceil \log_2 n \rceil}$ bounds `numConvexSubsets P` by $\sum_{k=0}^{2m} \binom{n}{k} < n^{2m + 1} \le n^{10 \log n}$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0` with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean`
- **Axioms**: Only `[propext, Classical.choice, Quot.sound]`
- **Statement Parity**: Verified 100% identical with `set_option pp.all true` between `Challenge` and `Solution`

## Attribution & References

- **Formalization**: Completed by **Gemini Neon**
- **Author & Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Original Paper**: P. Erdős, *Some more problems on elementary geometry*, Austral. Math. Soc. Gaz. 5 (1978), 52–54 ([PDF](https://www.renyi.hu/~p_erdos/1978-44.pdf)); [erdosproblems.com/838](https://www.erdosproblems.com/838)
- **Source Statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/838.lean`)
- **License**: Apache-2.0
