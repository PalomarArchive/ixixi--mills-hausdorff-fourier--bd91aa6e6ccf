import MillsMeasure.Fourier
import MillsMeasure.Endpoint
import Main

/-! Theorems 1.1 and 1.2 and Corollary 1.3 with the arithmetic input discharged. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

theorem schoenfeld : SchoenfeldInput := schoenfeld_of_RH riemannHypothesis

theorem endpoint_estimate {x y : ℝ} (hx : 366/5 ≤ x) (hxy : x ≤ y) :
    |Chebyshev.theta y - Chebyshev.theta x - (y-x)| ≤ 6 * √y * (log y)^2 :=
  theta_interval schoenfeld hx hxy

theorem exact_gauge :
    (0 < hausdorff K ∧ hausdorff K < ∞) ∧
    pathMeasure = hausdorff.restrict K ∧
    Tendsto (levelCost K) atTop (𝓝 (hausdorff K)) :=
  exact_gauge_of_input schoenfeld

theorem exact_prefix {j p : ℕ} (hp : p ∈ labels K j) :
    (0 < hausdorff (prefixSet j p) ∧ hausdorff (prefixSet j p) < ∞) ∧
    node j p = hausdorff.restrict (prefixSet j p) ∧
    hausdorff (prefixSet j p) = ENNReal.ofReal (pathMass (exponent j) p) ∧
    Tendsto (levelCost (prefixSet j p)) atTop (𝓝 (hausdorff (prefixSet j p))) :=
  exact_prefix_of_input schoenfeld hp

theorem stage_isFinite {S : Set ℝ} (h : S ⊆ K) (n : ℕ) : IsFiniteMeasure (stage S n) :=
  stage_finite schoenfeld h n

theorem weak_convergence {S : Set ℝ} (h : Admissible S) :
    ∃ μ : FiniteMeasure ℝ, (μ : Measure ℝ) = hausdorff.restrict S ∧
      Tendsto (finiteStage schoenfeld h) atTop (𝓝 μ) :=
  weak_of_input schoenfeld h

theorem transform_limit {S : Set ℝ} (h : Admissible S) (ξ : ℝ) :
    Tendsto (fun n => transform (stage S n) ξ) atTop
      (𝓝 (transform (hausdorff.restrict S) ξ)) :=
  transform_limit_of_input schoenfeld h ξ

theorem fourier_decay {S : Set ℝ} (h : Admissible S)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) : Decay (hausdorff.restrict S) α :=
  decay_of_input schoenfeld h ha ha'

theorem decay_K {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) :
    Decay (hausdorff.restrict K) α :=
  fourier_decay admissible_K ha ha'

theorem decay_prefix {j p : ℕ} (hp : p ∈ labels K j)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) :
    Decay (hausdorff.restrict (prefixSet j p)) α :=
  fourier_decay (Or.inr ⟨j,p,hp,rfl⟩) ha ha'

theorem fourier_dimension {S : Set ℝ} (h : Admissible S) :
    2/37 ≤ fourierDimension S :=
  dimension_of_input schoenfeld h

theorem sumset_interval {S : Set ℝ} (h : Admissible S) {n : ℕ} (hn : 38 ≤ n) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S n :=
  intervals_of_input schoenfeld h hn

theorem sumset_38 {S : Set ℝ} (h : Admissible S) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S 38 :=
  sumset_interval h le_rfl

theorem sumset_39 {S : Set ℝ} (h : Admissible S) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S 39 :=
  sumset_interval h (by decide)

end MillsMeasure
