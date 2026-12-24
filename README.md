# Reciprocals of Mills numbers

## Palomar comparison for two papers

This verification snapshot covers the [classification and dimension paper, version 2](https://doi.org/10.5281/zenodo.25584571) and the [gauge and Fourier paper](https://doi.org/10.5281/zenodo.25584558). The original classification for input bases at least three has a separate comparison in the rigidity repository. Both papers and their TeX sources are licensed under CC BY 4.0. The code is licensed under Apache-2.0.

Here the [Lean module port](https://github.com/shaikidris/grh-compact-module/tree/6086184d2edb7432be600ee775a661bb07c85f14) supplies the compact proof, and [MillsSchoenfeld](MillsSchoenfeld/README.md) adapts the forward estimate. The paper tag retains the original libraries. Run `lake build MillsReview.Challenge MillsReview.Solution` to build the comparison modules.

## Gauge and decay

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Lean 4 proofs of the main results in *An exact Hausdorff gauge and Fourier decay for reciprocals of Mills numbers*, Yuri Odagiri, preprint, 24 December 2026.

Let $K$ consist of the reciprocals of the real numbers $A>1$ for which $\lfloor A^{3^j}\rfloor$ is prime for every integer $j\ge 1$. A section fixes a finite initial sequence of these primes. It suffices to fix the last one, since taking the integer cube root recovers its predecessor. Throughout, $S$ denotes $K$ or any nonempty section. In Lean this condition is `MillsMeasure.Admissible S`, and the index $n$ represents $j=n+1$.

The gauge uses diameters. Set $h(0)=0$, use the following formula for $0<r\le e^{-1}$, and extend constantly for larger radii.

$$
h(r)=rR(\log(1/r)),\qquad
R(L)=\sqrt L\exp\left(\frac{(\log L)^2}{2\log 3}\right).
$$

## Results

The main statements are in [Statements.lean](MillsMeasure/Statements.lean) and [Proposition.lean](MillsMeasure/Proposition.lean), in the namespace `MillsMeasure`.

| Declaration | Conclusion |
|---|---|
| `theorem_1_1` | $0<\mathcal H^h(S)<\infty$. The costs of all level cylinders meeting $S$ sum to this mass in the limit. The finite-stage measures converge weakly to the restriction of $\mathcal H^h$ to $S$. |
| `theorem_1_2` | For every $0<\alpha<1/37$, the Fourier integral of that restriction, with kernel $\exp(-2\pi i x\xi)$, is bounded in modulus by $C_{S,\alpha}(1+\lvert\xi\rvert)^{-\alpha}$ for every real frequency. |
| `corollary_1_3` | The Fourier dimension of $S$ is at least $2/37$. For every integer $n\ge3$, an open interval consists of sums of $n$ points of $S$, with the summands given by a function on `Fin n`. |
| `proposition_4_1` | For $1\le m\le C\log(2P)$ and $0\le v\le1$, the von Mangoldt sum with phase $\xi(n+v)^{-1/m}$ has modulus at most $LP^{1-1/36+\epsilon}$ on every subinterval of $[P,2P)$, provided $P^{1/2-1/36}\le\lvert\xi\rvert P^{-1/m}/m\le P^{1+1/36}$ and the variation bound below holds. |

The complex weights satisfy $\lvert w(n)\rvert\le1$ and

$$
1+\sum_{P\le n<2P-1}\lvert w(n+1)-w(n)\rvert\le LP^{1/3},\qquad L\ge1.
$$

The threshold for $P$ depends only on $C$ and $\epsilon$. The proof of [Proposition 4.1](MillsMeasure/Proposition.lean) absorbs the two end jumps created by truncation and handles both signs of $\xi$. The weights may change at every integer. When at most $CP^{1/3}$ pairs differ, `few_changes` gives the bound with $L=1+2C$.

[MainResults.lean](MillsMeasure/MainResults.lean) also proves `exact_gauge` and `exact_prefix`, identifying the tree measures with the restricted Hausdorff measures. For each nonempty section, `original_section` also gives positive finite gauge measure before inversion. [Original.lean](MillsMeasure/Original.lean) bounds this mass between the reciprocal mass and $(p+1)^2$ times that mass, where $p$ is the last fixed prime.

The arguments start from [descendant masses](MillsMeasure/PathMass.lean), construct [finite Borel measures](MillsMeasure/TreeMeasure.lean), and prove the [sharp interval bound](MillsMeasure/Sharp.lean) and the [summable estimate over first primes](MillsMeasure/Majorant.lean). [Weak convergence](MillsMeasure/Weak.lean) connects the densities to the same measures used in the [Fourier argument](MillsMeasure/Fourier.lean).

For the sumset in Corollary 1.3, take a nonempty compact section $T\subseteq S$ and put $\mu=\mathcal H^h|_T$. The [Fourier average bound](MillsMeasure/FourierAverage.lean) converts short-interval mass estimates into

$$
\int_{-U}^U |\widehat\mu(\xi)|^2\,d\xi \ll_{T,\epsilon} U^\epsilon
\qquad (U=2^k,\ k\ge 0,\ \epsilon>0).
$$

In [section_cube](MillsMeasure/Fourier.lean), pointwise decay of order $1/40$ and the average bound with $\epsilon=1/80$ give $\widehat\mu^3\in L^1$. [Fourier inversion](MillsMeasure/Inversion.lean) then gives an open interval in $3T$. Compactness matters here since $0$ belongs to the closure of $K$ but lies outside $K$. Translating the interval by $(n-3)x$ for any $x\in T$ gives the result for $n\ge3$.

## Arithmetic dependencies

The final results have no outstanding prime-distribution or decay hypotheses. The conditional interfaces in [PrimeEstimates.lean](MillsMeasure/PrimeEstimates.lean), [Exact.lean](MillsMeasure/Exact.lean) and [Fourier.lean](MillsMeasure/Fourier.lean) isolate the estimate used in the proof. The theorem `schoenfeld` supplies it for all real $x\ge366/5$.

$$
\lvert\psi(x)-x\rvert < \frac{\sqrt{x}(\log x)^2}{8\pi}.
$$

Both the gauge and Fourier proofs in Lean use this bound. The paper also gives a gauge argument based on [Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552v2#page=2). The exponential sum in Proposition 4.1 is independent of this arithmetic input.

- [mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) supplies the metric measure construction, Chebyshev functions and Fourier analysis.
- [grh-lean, compact edition](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact) supplies `riemannHypothesis : RiemannHypothesis`. The upstream project credits Levent Alpöge with Claude.
- [SchoenfeldRH](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627) supplies `SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis`. [Endpoint.lean](MillsMeasure/Endpoint.lean) converts its threshold $73.2$ to $366/5$.
- [MillsRigidity](https://github.com/ixixi/mills-analytic-rigidity/tree/e095ed4fa39445c3ab73e4965e67dbfd3c7763da) supplies the sieve bound `MillsRigidity.primeDiameter`.
- [MillsUncond](https://github.com/ChironTheCentaur/rh-lab-mills/tree/36de9012904ae207add5febbd9c120a1a64f20f5) supplies `MillsUncond.mills_exists'` for nonemptiness via [Sidon](https://github.com/TomasOrtega/Sidon/tree/735de6d7c67b81a28b1e07e3f2661dbc17bb89d6).

## Companion to the analytic rigidity paper

For a real base $b>1$, let $W_b$ consist of the real numbers $x>1$ for which $\lfloor x^{b^n}\rfloor$ is prime for every integer $n\ge 1$.

**[Analytic classification, Theorem 1.1](https://doi.org/10.5281/zenodo.25584571).** Let $I$ be a finite index set, $c_i>1$ for each $i\in I$, and $d>1$. Suppose $F$ is real analytic on the open box $U=(1,\infty)^I$. Then $F$ maps $\prod_{i\in I} W_{c_i}$ into $W_d$ if and only if one of the following holds.

* $F$ is constant on $U$ with value in $W_d$.
* For a single coordinate $i\in I$ and integers $s,k$ with $s\ge 1$, $s+k\ge 1$ and $d=c_i^s$, the formula $F(x)=x_i^{c_i^k}$ holds for every $x\in U$.

[MillsCertificate.analytic_product](MillsReview/Challenge.lean) states this equivalence. Its [proof](MillsReview/Solution.lean) uses [MillsMeasure.product_gt_one](MillsMeasure/Rigidity.lean). For a self-map in one variable (`MillsMeasure.selfMaps_gt_one`), $d=c$ forces $s=1$ and $k\ge 0$ in the second case. Thus the nonconstant self-maps are precisely the iterates of $x\mapsto x^c$, including the identity. The arithmetic input `primeTree_gt_one` uses the pinned proof of the Riemann hypothesis. The classification is independent of the Fourier and gauge theorems.

* [Prune](MillsMeasure/Prune.lean) proves the weighted pruning theorem. For $0<\sigma<1$ a finite sum of $p^{-\sigma}$ over poor prime parents suffices. In particular, any fixed power saving on their dyadic count suffices.
* [FrequencyMean](MillsMeasure/FrequencyMean.lean) proves a mean-square bound on any interval of length three from the local and total coefficient masses. [ZeroLocal](MillsMeasure/ZeroLocal.lean) bounds zero multiplicities in a unit neighbourhood by a logarithm. [ZeroWeight](MillsMeasure/ZeroWeight.lean) sums the coefficients of the smoothed explicit formula.
* [SpectralParents](MillsMeasure/SpectralParents.lean) uses these estimates with [DetectorSpectrum](MillsMeasure/DetectorSpectrum.lean), [TrivialBound](MillsMeasure/TrivialBound.lean), [LocalKernel](MillsMeasure/LocalKernel.lean) and [LogWindows](MillsMeasure/LogWindows.lean). For $1<c\le 2$, `MillsMeasure.integer_parents` bounds the number of **integer** parents with $480\log p\,|Q(p)|<p^{c-1}$ in $[Y,2Y)$ by $D Y^{2-c}(\log Y)^2$. The constant $D$ is absolute. The starting scale may depend on $c$. Above two, [PrimeBranching](MillsMeasure/PrimeBranching.lean) supplies the required branching directly.
* [Variance](MillsMeasure/Variance.lean) and [PoorCount](MillsMeasure/PoorCount.lean) give an alternative proof from a relative mean square, with $512$ in place of $480$. Only the alternative `product_of_selberg` takes the implication in [Cully-Hugill and Dudek, Theorem 1](https://arxiv.org/pdf/2206.00433v2) as an external input.

[AllBases](MillsMeasure/AllBases.lean) proves $\dim_H W_c=1$ for every real $c>1$. For $1<c\le 2$ the number of primes $Y\le p<2Y$ for which the section $\lfloor x^c\rfloor=p$ has dimension below one is $O(Y^{2-c}(\log Y)^2)$, with an absolute constant and a starting scale depending on $c$. For $c>2$ every sufficiently large prime gives a section of dimension one.

* [Retained](MillsMeasure/Retained.lean) bounds the primes lost after the initial pruning step with a second exponent. [FullTail](MillsMeasure/FullTail.lean) retains all large primes for $c>2$.
* [TreeDimension](MillsMeasure/TreeDimension.lean) proves the dimension of each section on a prime tree. It uses a decoder with every Hölder exponent between zero and one.

The following checks cover 36 declarations, including the all-base classification and the separate mean-square reduction.

```bash
lake build MillsMeasure.AllBases MillsMeasure.PoorCount
lake env lean -DwarningAsError=true checks/Rigidity.lean
lake env lean -DwarningAsError=true checks/PoorCount.lean
```

## Independent statements for the two papers

[MillsReview/Challenge.lean](MillsReview/Challenge.lean) states the all-base classification, the dimension theorem, the gauge identity for level costs, the transform bound and the interval in every sum with at least three summands. [Solution.lean](MillsReview/Solution.lean) imports the proofs separately. Only the statement templates have proof placeholders. Run `lake build MillsReview.Challenge MillsReview.Solution` before `lake comparator`. The additional weak convergence and Fourier dimension assertions are in [Statements.lean](MillsMeasure/Statements.lean).

## Reproduce

Use Git and elan from the repository root. [lean-toolchain](lean-toolchain) selects Lean 4.35.0. Keep the revisions in [lake-manifest.json](lake-manifest.json). Allow time and memory for the first build, including the two analytic number theory dependencies.

```bash
lake resolve-deps
lake exe cache get
lake build
lake env lean checks/Verify.lean
```

[Verify.lean](checks/Verify.lean) prints the types and axiom lists of 460 public theorems. The reference run reported only `propext`, `Classical.choice` and `Quot.sound` for every one. To replay the project declarations against their imports with the Lean kernel, run `LEAN_NUM_THREADS=1 lake env leanchecker -v MillsMeasure`.

Yuri Odagiri supplied the research notes and directed the project. OpenAI Codex (GPT-6) developed and tested the Lean proofs in this repository. The build and axiom checks do not constitute independent peer review.

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584558) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
