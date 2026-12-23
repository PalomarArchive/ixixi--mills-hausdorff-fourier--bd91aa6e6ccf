module

public import MillsMeasure.Moderate

/-! Integration by parts for decreasing real amplitudes. No restriction
on the sign of the frequency is needed. -/
@[expose] public noncomputable section
open Set Real MeasureTheory
namespace MillsMeasure

theorem wave_deriv (ξ x : ℝ) :
    HasDerivAt (fun t => wave (ξ*t))
      (wave (ξ*x) * ((2*π*ξ:ℝ) * Complex.I)) x := by
  have he := (((((hasDerivAt_id' x).const_mul ξ).const_mul
    (2*π)).ofReal_comp).mul_const Complex.I).cexp
  simpa only [mul_one,wave] using he

theorem decreasing_parts {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Icc a b)) (hn : ∀ x ∈ Icc a b, f' x ≤ 0)
    (hf : ∀ x ∈ Icc a b, 0 ≤ f x) (ξ : ℝ) :
    |ξ| * ‖∫ x in a..b, (f x:ℂ) * wave (ξ*x)‖ ≤ 2 * f a := by
  let C : ℂ := (2*π*ξ:ℝ) * Complex.I
  let g (x : ℝ) := wave (ξ*x)
  have h₁ (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun t => (f t:ℂ)) (f' x:ℂ) x :=
    (hd _ (by rwa [uIcc_of_le hab] at hx)).ofReal_comp
  have h₂ (x) (_ : x ∈ uIcc a b) : HasDerivAt g (g x*C) x := wave_deriv ξ x
  have h₃ : IntervalIntegrable (fun t => (f' t:ℂ)) volume a b :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact Complex.continuous_ofReal.comp_continuousOn hc)
  have h₄ : IntervalIntegrable (fun t => g t*C) volume a b := by
    apply Continuous.intervalIntegrable
    unfold g wave
    fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul h₁ h₂ h₃ h₄
  simp only [← mul_assoc,intervalIntegral.integral_mul_const] at he
  have he' : (∫ x in a..b, f' x) = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hd _ (by rwa [uIcc_of_le hab] at hx))
      (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
  have hnorm : ‖∫ x in a..b, (f' x:ℂ)*g x‖ ≤ f a - f b := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
    rw [← neg_sub,← he',← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    simp only [norm_mul,g,norm_wave,mul_one,Complex.norm_real,norm_eq_abs,abs_of_nonpos (hn _ hx)]
  have hb (x) (hx : x ∈ Icc a b) : ‖(f x:ℂ)*g x‖ = f x := by
    unfold g
    rw [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_nonneg (hf _ hx),norm_wave,mul_one]
  have hc' : |ξ| ≤ ‖C‖ := by
    unfold C
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,norm_eq_abs,
      abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left hc' (norm_nonneg _)).trans ?_
  change ‖∫ x in a..b, (f x:ℂ)*g x‖ * ‖C‖ ≤ _
  rw [← norm_mul,he]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hnorm).trans ?_)
  rw [hb b (right_mem_Icc.mpr hab),hb a (left_mem_Icc.mpr hab)]
  linarith

end MillsMeasure
