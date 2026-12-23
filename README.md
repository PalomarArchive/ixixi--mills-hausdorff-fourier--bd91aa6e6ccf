# Reciprocals of Mills numbers

Partial Lean 4 formalization for *An exact Hausdorff gauge and Fourier decay for reciprocals of Mills numbers* by Yuri Odagiri, 23 December 2026.

A Mills number here is a real $A>1$ such that $\lfloor A^{3^j}\rfloor$ is prime for every integer $j\ge 1$. Let $K$ be the set of their reciprocals. We study Hausdorff measure with diameter cost

$$
h(r)=rR(\log(1/r)),\qquad
R(L)=\sqrt L\exp\left(\frac{(\log L)^2}{2\log 3}\right).
$$

The formula for $h$ is used near zero. The Lean index $n$ means $j=n+1$, so the first test uses $A^3$. The Fourier kernel is $\exp(-2\pi i x\xi)$.

## Scope of the proofs

The project checks the geometry, the reduction of exact measure to local estimates, and the implication from Fourier decay to an interval in a sumset. **The exact mass and Fourier decay of the Mills measure still have unproved inputs in Lean.** All theorem names below are in the namespace `MillsMeasure`.

| Source | Main declarations | What is checked |
|---|---|---|
| [Gauge](MillsMeasure/Gauge.lean) | `gauge_triple`, `gauge_mono`, `gauge_tendsto_zero` | $R(3L)=3LR(L)$ for $L>0$, monotonicity on $[0,e^{-1}]$ and the limit at zero |
| [Cylinder](MillsMeasure/Cylinder.lean) | `child_subset`, `parent_child_width` | Nesting and two explicit bounds for the width ratio, uniform in $m\ge1$ |
| [Paths](MillsMeasure/Paths.lean), [Existence](MillsMeasure/Existence.lean) | `compact_cylinder`, `K_nonempty`, `not_isClosed_K` | Nonemptiness of $K$ and compactness of fixed sections. Zero belongs to the closure of $K$ and lies outside $K$ |
| [GaugeMeasure](MillsMeasure/GaugeMeasure.lean), [Identification](MillsMeasure/Identification.lean) | `identify_of_covers`, `section_identification` | Sharp small-interval and cylinder estimates imply exact restricted measure and convergence of level costs for a positive finite measure carried by the section |
| [Global](MillsMeasure/Global.lean) | `split_levelCost`, `global_identification` | The first sections partition the costs. The local hypotheses and a summable majorant yield the full identity |
| [PrimeEstimates](MillsMeasure/PrimeEstimates.lean) | `theta_interval`, `prime_count_bounds` | A bound on the Chebyshev function $\psi$ implies quantitative endpoint estimates, including a two-sided count on $(x,y]$ |
| [Exponents](MillsMeasure/Exponents.lean), [Decay](MillsMeasure/Decay.lean) | `typeII_savings`, `dyadic_margin`, `decay_of_blocks` | Exponent comparisons for $\alpha<1/37$ and summation of geometrically bounded dyadic differences, assuming the decomposition, starting bound and convergence |
| [Inversion](MillsMeasure/Inversion.lean), [Sumset](MillsMeasure/Sumset.lean) | `interval_of_decay`, `section_interval_38` | For a compact carrier of a nonzero finite positive measure with decay of order $\alpha$, the actual $n$-fold sum contains an open interval when $n\alpha>1$ |

The last implication uses convolution, Schwartz test functions and Fourier inversion. The specialization to 38 summands takes decay at $2/75$ on that section. Decay at $1/38$ gives the 39-summand result.

The construction and estimates for the path measures, the uniform majorant, weak convergence, and the weighted prime exponential sum are outside the checked proofs. The numerical estimate in [Chen, Section 2](https://arxiv.org/pdf/2612.13952v1#page=1) is the explicit hypothesis `SchoenfeldInput`. The gauge argument in the paper uses [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552v2#page=2) separately.

## Reproduce

Use Git and elan with the included toolchain and manifest. The initial build needs access to the pinned dependencies. Fetching the mathlib cache saves build time.

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Verify.lean
```

[Verify.lean](checks/Verify.lean) prints the types and axiom lists of 68 theorems. The reference run on Lean 4.35.0 reported only `propext`, `Classical.choice` and `Quot.sound`. Inspect the hypotheses in the types to see which conclusions are conditional.

- [mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
- [MillsUncond at 36de9012](https://github.com/ChironTheCentaur/rh-lab-mills/tree/36de9012904ae207add5febbd9c120a1a64f20f5) supplies the unconditional existence theorem via [Sidon at 735de6d7](https://github.com/TomasOrtega/Sidon/tree/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6). This input is used only for nonemptiness and results depending on it.

Yuri Odagiri supplied the research notes and directed the project. OpenAI Codex (GPT-6) drafted and tested the Lean development. No independent review is claimed.
