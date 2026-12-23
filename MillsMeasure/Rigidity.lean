import MillsMeasure.MainResults
import MillsMeasure.Variance
import MillsRigidity.Extension

/-! An application of the endpoint estimate to the analytic rigidity
theorem, in the toolchain that already includes the arithmetic input. -/
noncomputable section
open MillsRigidity Set
namespace MillsMeasure

theorem primeTree_gt_two {c : ℝ} (hc : 2 < c) : Nonempty (PrimeTree c) :=
  tree_gt_two schoenfeld shortCount hc

theorem product_gt_two {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (hc : ∀ i, 2 < c i)
    (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => MillsRigidity.W (c i))) (MillsRigidity.W d) ↔
      (∃ b ∈ MillsRigidity.W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
  productClassification (fun i => by linarith [hc i]) hd
    (fun i => Classical.choice (primeTree_gt_two (hc i))) hF

theorem product_of_shortVariance {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (hc : ∀ i, 1 < c i)
    (hv : ∀ i, c i ≤ 2 → Prune.ShortVariance (c i))
    (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => MillsRigidity.W (c i))) (MillsRigidity.W d) ↔
      (∃ b ∈ MillsRigidity.W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) := by
  have trees (i : ι) : Nonempty (PrimeTree (c i)) := by
    rcases lt_or_ge 2 (c i) with h|h
    · exact primeTree_gt_two h
    exact Prune.tree_of_fewPoor (hc i) (by norm_num : (0:ℝ) < 64)
      (Prune.fewPoor_of_variance (hc i) h (hv i h))
  exact productClassification hc hd (fun i => Classical.choice (trees i)) hF

/-- The only external input is Theorem 1 of Cully-Hugill and Dudek.
The Riemann hypothesis in that theorem is supplied by the upstream proof. -/
theorem product_of_selberg {ι : Type*} [Fintype ι]
    {c : ι → ℝ} {d : ℝ} {F : (ι → ℝ) → ℝ}
    (hc : ∀ i, 1 < c i)
    (hCD : RiemannHypothesis → Prune.RelativeEstimate)
    (hd : 1 < d) (hF : AnalyticOnNhd ℝ F (Box 1)) :
    MapsTo F (Grid (fun i => MillsRigidity.W (c i))) (MillsRigidity.W d) ↔
      (∃ b ∈ MillsRigidity.W d, ∀ x ∈ Box 1, F x = b) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s+k ∧ d = c i ^ s ∧
        ∀ x ∈ Box 1, F x = (x i) ^ (c i ^ k) :=
  product_of_shortVariance hc (fun i hi =>
    Prune.shortVariance_of_relative (hc i) hi (hCD riemannHypothesis)) hd hF

end MillsMeasure
