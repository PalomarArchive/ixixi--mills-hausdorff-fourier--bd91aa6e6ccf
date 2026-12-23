module

public import Sidon.NumberTheory.SmoothedZeroBounds

/-! In short logarithmic windows, retain the exponential decay of the
trivial zeros before summing their contributions. -/
@[expose] public noncomputable section
open Real Sidon RiemannGaussian
namespace MillsMeasure.Prune

private theorem trivial_decay (j n : ℕ) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖spectralSmoothing n h (RosserSchoenfeldTrivialPrimitive.term j) t‖ ≤
      exp (-2*t) * (4*h^n) * RosserSchoenfeldTrivialPrimitive.weight j := by
  let z : ℂ := -2 * ((j:ℂ) + 1)
  have hr : z.re ≤ -2 := by
    unfold z
    simp
  have hz : z ≠ 0 := by
    intro hz
    rw [hz] at hr
    norm_num at hr
  have he : ‖Complex.exp (z*t)‖ ≤ exp (-2*t) := by
    rw [Complex.norm_exp]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr ht)
  have heq : ‖spectralSmoothing n h (RosserSchoenfeldTrivialPrimitive.term j) t‖ =
      ‖Complex.exp (z*t)‖ * ‖spectralSmoothing n h (RosserSchoenfeldTrivialPrimitive.term j) 0‖ := by
    rw [trivialTerm_eq_neg_exponentialAtom, spectralSmoothing_const_mul,
      spectralSmoothing_const_mul, spectralSmoothing_exponentialZeroAtom hz,
      spectralSmoothing_exponentialZeroAtom hz]
    simp
  rw [heq,mul_assoc (exp _)]
  exact mul_le_mul he (spectralSmoothing_trivialTerm_norm_le j n hh le_rfl)
    (norm_nonneg _) (exp_pos _).le

theorem trivial_bound (n : ℕ) {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    ‖spectralSmoothing n h RosserSchoenfeldTrivialPrimitive.value t‖ ≤
      exp (-2*t) * ((Real.pi ^ 2 / 6) * h ^ n) := by
  rw [spectralSmoothing_trivialPrimitive_eq_tsum n hh ht]
  have hs := RosserSchoenfeldTrivialPrimitive.hasSum_weight.summable.mul_left (exp (-2*t) * (4*h^n))
  have hnorm := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => trivial_decay j n hh ht)
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum (fun j => trivial_decay j n hh ht) hs).trans ?_)
  rw [tsum_mul_left, RosserSchoenfeldTrivialPrimitive.hasSum_weight.tsum_eq]
  exact le_of_eq (by ring)

end MillsMeasure.Prune
