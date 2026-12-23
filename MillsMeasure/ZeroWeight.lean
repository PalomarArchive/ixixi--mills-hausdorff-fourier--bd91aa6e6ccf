module

public import MillsMeasure.DetectorSpectrum
public import MillsMeasure.FrequencyMean

/-! The order-three smoothed detector has total coefficient mass on the
scale of the inverse smoothing width, up to the local zero count. -/

@[expose] public noncomputable section
open RiemannGaussian Real Sidon Finset
namespace MillsMeasure.Prune

private def binProfile (Y : ℝ) (k : ℕ) : ℝ :=
  2000000 * Y^2 / ((Y+k) * (Y+k+1))

private theorem profile_sum {Y : ℝ} (hy : 0 < Y) (N : ℕ) :
    ∑ k ∈ range N, binProfile Y k ≤ 2000000 * Y := by
  let F (k : ℕ) := 2000000 * Y^2 / (Y+k)
  have he (k : ℕ) : binProfile Y k = F k - F (k+1) := by
    unfold binProfile F
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub']
  refine (sub_le_self _ (by unfold F; positivity)).trans_eq ?_
  unfold F
  rw [Nat.cast_zero, add_zero]
  field_simp

private theorem high_profile {Y R : ℝ} {k : ℕ} (hy : 2 ≤ Y)
    (hk : Y < k) (hr : (k:ℝ) ≤ R) :
    24 / R^3 / (1 / (20*Y))^3 ≤ binProfile Y k := by
  have hp : 0 < Y := by linarith
  have hR : 0 < R := by linarith
  have hd : (Y+k) * (Y+k+1) ≤ 6 * R^2 := by
    calc
      _ ≤ (2*R) * (3*R) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  unfold binProfile
  calc
    _ = 192000 * Y^3 / R^3 := by field_simp; ring
    _ ≤ 192000 * Y^2 / R^2 := by
      field_simp
      linarith
    _ ≤ 2000000 * Y^2 / (6*R^2) := by
      field_simp
      norm_num
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd

private theorem coeff_profile {Y T : ℝ} {k : ℕ} (hy : 2 ≤ Y) (ρ : NontrivialZetaZero)
    (hk : (k:ℝ) ≤ ‖(ρ:ℂ)‖) :
    ‖lowCoeff 1 (1/(20*Y)) T ρ‖ ≤ (analyticZetaZeroMultiplicity ρ : ℝ) * binProfile Y k := by
  have hp : 0 < Y := by linarith
  have hh : 0 < 1 / (20*Y) := by positivity
  have hw : ((↑(1:ℕ):ℝ)+2) * (1/(20*Y)) ≤ 1 := by
    rw [Nat.cast_one, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  rcases le_or_gt (k:ℝ) Y with hs|hs
  · have hf : 3 ≤ binProfile Y k := by
      have hd : (Y+k) * (Y+k+1) ≤ 6 * Y^2 := by
        calc
          _ ≤ (2*Y) * (3*Y) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ = _ := by ring
      unfold binProfile
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    exact (coeff_bound 1 hh hw ρ).trans
      ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)))
  have h1 := spectralSmoothing_exponentialZeroAtom_norm_le_high
    (NontrivialZetaZero.coe_ne_zero ρ) (NontrivialZetaZero.zero_lt_re ρ).le 1 hh.le 0
  push_cast at h1
  have he : exp ((ρ:ℂ).re * (0 + ((↑(1:ℕ):ℝ)+2) * (1/(20*Y)))) ≤ 3 := by
    refine (exp_le_exp.mpr ?_).trans (by linarith [exp_one_lt_d9] : exp 1 ≤ 3)
    rw [zero_add]
    exact (mul_le_of_le_one_left (by positivity) ρ.re_lt_one.le).trans hw
  have hu : ‖spectralSmoothing 1 (1/(20*Y)) (exponentialZeroAtom (ρ : ℂ)) 0‖ ≤
      24 / ‖(ρ:ℂ)‖ ^ 3 := by
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    norm_num at he ⊢
    linarith
  unfold lowCoeff
  split
  · rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
      norm_mul, Complex.norm_natCast, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hu (by positivity)).trans (high_profile hy hs hk))
      (Nat.cast_nonneg _)
  · rw [norm_zero]
    unfold binProfile
    positivity

/-- Uniform in the cutoff, even when it exceeds the inverse width by a power. -/
theorem low_weight {Y T B : ℝ} (hy : 2 ≤ Y) (hT : 2 ≤ T) (hB : 0 < B)
    (hloc : ∀ y : ℝ, |y| ≤ 4 * T → ∀ S : Finset NontrivialZetaZero,
      (∀ ρ ∈ S, |(ρ : ℂ).im - y| ≤ 1) → (∑ ρ ∈ S, (analyticZetaZeroMultiplicity ρ : ℝ)) ≤ B) :
    (∑ ρ ∈ boundedNontrivialZeros T, ‖lowCoeff 1 (1/(20*Y)) T ρ‖) ≤ 10^9 * B * Y := by
  have hp : 0 < Y := by linarith
  have hω : ∀ ρ ∈ boundedNontrivialZeros T, |(ρ:ℂ).im| ≤ T :=
    fun ρ hρ => (Complex.abs_im_le_norm _).trans (mem_boundedNontrivialZeros.mp hρ)
  refine (bins_le (w := fun ρ => (analyticZetaZeroMultiplicity ρ : ℝ))
    (ω := fun ρ => (ρ:ℂ).im) hT hω (fun y hy S _ => hloc y hy S)
    (x := 0) (by rw [abs_zero]; linarith) (binProfile Y)
    (fun _ => by unfold binProfile; positivity) _ ?_).trans ?_
  · intro ρ _
    apply coeff_profile hy
    rw [zero_sub, abs_neg]
    exact (Nat.floor_le (abs_nonneg _)).trans (Complex.abs_im_le_norm _)
  · apply (mul_le_mul_of_nonneg_left (profile_sum hp _) (by positivity)).trans
    nlinarith [mul_pos hp hB]

end MillsMeasure.Prune
