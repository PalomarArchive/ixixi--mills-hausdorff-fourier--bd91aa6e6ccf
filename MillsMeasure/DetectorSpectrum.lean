module

public import Sidon.NumberTheory.SmoothedZeroBounds
public import Sidon.NumberTheory.DirichletMeanSquare

/-! Keep the phases of the low zeros in the smoothed explicit formula. -/
@[expose] public noncomputable section
open Real RiemannGaussian Sidon
namespace MillsMeasure.Prune

def zeroMass : ℝ := ∑' ρ : NontrivialZetaZero,
  (analyticZetaZeroMultiplicity ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2

def lowCoeff (n : ℕ) (h T : ℝ) (ρ : NontrivialZetaZero) : ℂ :=
  if ‖(ρ : ℂ)‖ < T then
    (analyticZetaZeroMultiplicity ρ : ℂ) *
    spectralSmoothing n h (exponentialZeroAtom (ρ : ℂ)) 0 / (h:ℂ)^(n+2)
  else 0

def lowSum (n : ℕ) (h T : ℝ) : ℝ → ℂ :=
  finiteFrequencySum (boundedNontrivialZeros T) (lowCoeff n h T) (fun ρ => (ρ:ℂ).im)

theorem coeff_bound (n : ℕ) {h T : ℝ} (hh : 0 < h) (hw : ((n:ℝ)+2)*h ≤ 1)
    (ρ : NontrivialZetaZero) :
    ‖lowCoeff n h T ρ‖ ≤ 3 * (analyticZetaZeroMultiplicity ρ : ℝ) := by
  unfold lowCoeff
  split
  · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
      norm_mul,Complex.norm_natCast, div_le_iff₀ (by positivity)]
    have h1 := spectralSmoothing_exponentialZeroAtom_norm_le
      (NontrivialZetaZero.coe_ne_zero ρ) (NontrivialZetaZero.zero_lt_re ρ).le n hh.le 0
    push_cast at h1
    have he : exp ((ρ:ℂ).re * (0 + ((n:ℝ)+2)*h)) ≤ 3 := by
      refine (exp_le_exp.mpr ?_).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])
      rw [zero_add]
      exact (mul_le_of_le_one_left (by positivity)
        (NontrivialZetaZero.re_lt_one ρ).le).trans hw
    have h2 := h1.trans (mul_le_mul_of_nonneg_right he (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (analyticZetaZeroMultiplicity ρ))).trans_eq
      (by ring)
  · rw [norm_zero]
    positivity

private theorem low_factor (rh : RiemannHypothesis) (n : ℕ) {h : ℝ} (hh : 0 < h)
    (t T : ℝ) (ρ : NontrivialZetaZero) :
    (if ‖(ρ : ℂ)‖ < T then (analyticZetaZeroMultiplicity ρ : ℂ) *
      spectralSmoothing n h (exponentialZeroAtom (ρ : ℂ)) t else 0) =
    ((exp (t/2) * h^(n+2) : ℝ) : ℂ) * (lowCoeff n h T ρ * frequencyChar (ρ:ℂ).im t) := by
  have hr := rh ρ ρ.property.1 ρ.property.2.1 ρ.property.2.2
  have hs : (ρ:ℂ) * (t:ℂ) = ((t/2:ℝ):ℂ) + (ρ:ℂ).im * (t:ℂ) * Complex.I := by
    have hz := Complex.re_add_im (ρ:ℂ)
    rw [hr] at hz
    push_cast at hz ⊢
    linear_combination -(t:ℂ) * hz
  unfold lowCoeff frequencyChar
  split
  · rw [spectralSmoothing_exponentialZeroAtom (NontrivialZetaZero.coe_ne_zero ρ),
      spectralSmoothing_exponentialZeroAtom (NontrivialZetaZero.coe_ne_zero ρ),
      hs,Complex.exp_add,← Complex.ofReal_exp]
    simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,
      Complex.ofReal_mul,Complex.ofReal_pow]
    have hne : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  · ring

private theorem low_tail (rh : RiemannHypothesis) (n : ℕ) {h t T : ℝ} (hh : 0 < h)
    (ht : 0 ≤ t) (hT : 0 < T) :
    ‖∑' ρ : NontrivialZetaZero, (analyticZetaZeroMultiplicity ρ : ℂ) *
        spectralSmoothing n h (exponentialZeroAtom (ρ : ℂ)) t‖ ≤
      exp (t/2) * h^(n+2) * ‖lowSum n h T t‖ +
      exp (t + ((n:ℝ)+2)*h) * 2^(n+2) / T^n * zeroMass := by
  let L := t + ((n+2:ℕ):ℝ) * h
  let f := fun ρ : NontrivialZetaZero => (analyticZetaZeroMultiplicity ρ : ℂ) *
    spectralSmoothing n h (exponentialZeroAtom (ρ : ℂ)) t
  let lo := fun ρ : NontrivialZetaZero => if ‖(ρ : ℂ)‖ < T then f ρ else 0
  let hi := fun ρ : NontrivialZetaZero => if T ≤ ‖(ρ : ℂ)‖ then f ρ else 0
  let C := exp L * 2^(n+2) / T^n
  have hL : 0 ≤ L := by unfold L; positivity
  have hs : ∀ ρ, ρ ∉ boundedNontrivialZeros T → lo ρ = 0 := by
    intro ρ hρ
    exact ite_eq_right (fun h => hρ (mem_boundedNontrivialZeros.mpr h.le))
  have hhi : Summable hi := by
    apply Summable.of_norm
    refine (RosserSchoenfeldZeroMass.norm_square_mass_summable.mul_left C).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun ρ => ?_)
    unfold hi
    split
    · exact weighted_spectral_atom_norm_le_high (Nat.cast_nonneg _) hT (by assumption)
        (NontrivialZetaZero.zero_lt_re ρ).le (NontrivialZetaZero.re_lt_one ρ).le n hh.le hL
    · rw [norm_zero]
      unfold C
      positivity
  have splitSum : (∑' ρ, f ρ) = (∑' ρ, lo ρ) + ∑' ρ, hi ρ := by
    rw [← (summable_of_ne_finset_zero hs).tsum_add hhi]
    apply tsum_congr
    intro ρ
    rcases lt_or_ge ‖(ρ : ℂ)‖ T with h|h
    · simp [lo, hi, h, not_le.mpr h]
    · simp [lo, hi, h, not_lt.mpr h]
  have hlo : (∑' ρ, lo ρ) = ((exp (t/2) * h^(n+2):ℝ):ℂ) * lowSum n h T t := by
    rw [tsum_eq_sum hs, lowSum,finiteFrequencySum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρ _ => low_factor rh n hh t T ρ
  change ‖∑' ρ, f ρ‖ ≤ _
  rw [splitSum,hlo]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  · have hb := smoothed_zeta_high_tail_norm_le n hT hh.le hL
    push_cast at hb
    exact hb

/-- An unusually small smoothed count forces a large finite exponential sum. -/
theorem low_large (rh : RiemannHypothesis) (n : ℕ) {h t T : ℝ} (hh : 0 < h)
    (ht : 0 ≤ t) (hT : 0 < T) (hw : ((n:ℝ)+2)*h ≤ 1)
    (hv : ‖spectralSmoothing n h RosserSchoenfeldTrivialPrimitive.value t‖ ≤
      exp t * h^(n+2) / 8)
    (htail : 12 * 2^(n+2) * (2*zeroMass) ≤ T^n * h^(n+2))
    (hsmall : (fwdDiff h)^[n+2] (smoothedMangoldt n) t ≤ exp t * h^(n+2) / 4) :
    exp t / 4 ≤ ‖lowSum n h T t‖^2 := by
  let Z := ∑' ρ : NontrivialZetaZero, (analyticZetaZeroMultiplicity ρ : ℂ) *
    spectralSmoothing n h (exponentialZeroAtom (ρ : ℂ)) t
  have hZ : Z = ∑' ρ : NontrivialZetaZero, (analyticZetaZeroMultiplicity ρ : ℂ) *
      (Complex.exp ((ρ : ℂ) * t) *
        ((Complex.exp ((ρ : ℂ) * h) - 1) / (ρ : ℂ)) ^ (n + 2)) := by
    apply tsum_congr
    intro ρ
    rw [spectralSmoothing_exponentialZeroAtom (NontrivialZetaZero.coe_ne_zero ρ)]
  have hmain : Complex.exp (t : ℂ) * (Complex.exp (h : ℂ) - 1) ^ (n + 2) =
      ((exp t * (exp h - 1) ^ (n + 2) : ℝ) : ℂ) := by push_cast; rfl
  have he := smoothed_explicit_formula n hh.le ht
  rw [← hZ, hmain] at he
  have hre := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.add_re,Complex.sub_re] at hre
  have hb : exp t * h^(n+2) ≤ exp t * (exp h - 1)^(n+2) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hh.le (by linarith [add_one_le_exp h]) _) (exp_pos _).le
  have hm : 5 * (exp t * h^(n+2)) / 8 ≤ ‖Z‖ := by
    let V := spectralSmoothing n h RosserSchoenfeldTrivialPrimitive.value t
    have hv' : -V.re ≤ exp t * h^(n+2) / 8 :=
      (neg_le_abs V.re).trans ((Complex.abs_re_le_norm V).trans hv)
    unfold V at hv'
    linarith only [Complex.re_le_norm Z,hre,hb,hv',hsmall]
  have hu := hm.trans (low_tail rh n hh ht hT)
  have ht' : exp (t + ((n:ℝ)+2)*h) * 2^(n+2) / T^n * zeroMass ≤
      exp t * h^(n+2) / 8 := by
    have hp : 0 ≤ zeroMass := tsum_nonneg (fun _ => by positivity)
    rw [exp_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hle : exp (((n:ℝ)+2)*h) ≤ 3 :=
      (exp_le_exp.mpr hw).trans (by linarith [exp_one_lt_d9])
    calc
      _ ≤ exp t * 3 * 2^(n+2) * zeroMass := by gcongr
      _ ≤ _ := by linear_combination exp t / 8 * htail
  have het : exp t = exp (t/2) * exp (t/2) := by rw [← exp_add,add_halves]
  have hlt : exp (t/2) / 2 ≤ ‖lowSum n h T t‖ := by
    apply le_of_mul_le_mul_left _ (show 0 < exp (t/2)*h^(n+2) by positivity)
    rw [het] at hu ht'
    linarith
  rw [het]
  exact le_trans (by ring_nf; exact le_rfl) (pow_le_pow_left₀ (by positivity) hlt 2)

end MillsMeasure.Prune
