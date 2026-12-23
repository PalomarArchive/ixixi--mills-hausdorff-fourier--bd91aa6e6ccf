module

public import Sidon.NumberTheory.RiemannGaussian.RiemannXiGlobalLogDerivative
public import Sidon.NumberTheory.RiemannGaussian.ZetaGlobalSignedBudget
public import Sidon.NumberTheory.RiemannGaussian.ZetaSignedPrimeSeries
public import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries

/-! A local bound for zero multiplicities, from the reflected logarithmic
derivative of the completed zeta function on the line of real part two. -/
@[expose] public noncomputable section
open RiemannGaussian Real
namespace MillsMeasure.Prune

private theorem zeta_vertical :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ s : ℂ, s.re = 2 → ‖logDeriv riemannZeta s‖ ≤ Z := by
  let f : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  refine ⟨∑' n, ‖LSeries.term f 2 n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro s hs
  have h : 1 < s.re := by linarith
  have hsum : Summable (LSeries.term f s) := ArithmeticFunction.LSeriesSummable_vonMangoldt h
  rw [← norm_neg, neg_logDeriv_riemannZeta_eq_vonMangoldt h]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans (le_of_eq ?_)
  apply tsum_congr
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]
  norm_num

private theorem xi_vertical :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ s : ℂ, s.re = 2 → |s.im| ≤ 4 * T →
      ‖logDeriv riemannXi s‖ ≤ C * log T := by
  obtain ⟨Z, hZ, hz⟩ := zeta_vertical
  obtain ⟨A, hA, ha⟩ := Complex.exists_norm_digamma_div_two_le_log
    (a := 2) (b := 2) (by norm_num)
  let D := Z + 2 + ‖Complex.log (π : ℂ)‖
  have hD : 0 < D := by unfold D; positivity
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨D / log 2 + 2 * A, by positivity, ?_⟩
  intro T ht s hs hy
  have hlog : log (|s.im| + 2) ≤ 4 * log T := by
    have h : 5 ≤ T^3 := le_trans (by norm_num : (5 : ℝ) ≤ 2^3)
      (pow_le_pow_left₀ (by norm_num) ht 3)
    have ht' : |s.im| + 2 ≤ T^4 := by
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ T by linarith)]
    simpa using (log_le_log (by positivity) ht').trans_eq (log_pow T 4)
  have hdig := (ha s hs.ge hs.le).trans (mul_le_mul_of_nonneg_left hlog hA.le)
  have hmain : D ≤ D / log 2 * log T := by
    calc
      _ = D / log 2 * log 2 := (div_mul_cancel₀ D h2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ht) (by positivity)
  have h1 : ‖1 / (s - 1)‖ ≤ 1 := by
    have hden : 1 ≤ ‖s - 1‖ := (by norm_num [hs] : (1:ℝ) ≤ (s - 1).re).trans
      (Complex.re_le_norm _)
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by simpa)
  have h0 : ‖1 / s‖ ≤ 1 := by
    have hden : 1 ≤ ‖s‖ := (show 1 ≤ s.re by linarith).trans (Complex.re_le_norm _)
    rw [norm_div, norm_one]
    exact (div_le_iff₀ (zero_lt_one.trans_le hden)).mpr (by simpa)
  have hbudget := zeta_global_complex_budget (s := s) (by linarith)
  unfold zetaGlobalRegularCorrection at hbudget
  rw [show logDeriv riemannXi s = logDeriv riemannZeta s + (1 / (s - 1) +
      (1 / s - Complex.log π / 2 + Complex.digamma (s / 2) / 2)) by
    rw [← hbudget]; ring]
  have hrest := norm_sub_le (1 / s) (Complex.log π / 2)
  rw [norm_div (Complex.log π), Complex.norm_ofNat] at hrest
  refine (norm_add_le _ _).trans ((add_le_add (hz s hs) ((norm_add_le _ _).trans
    (add_le_add h1 ((norm_add_le _ _).trans (add_le_add_left hrest _))))).trans ?_)
  rw [norm_div (Complex.digamma _), Complex.norm_ofNat]
  unfold D at *
  linarith [norm_nonneg (Complex.log (π : ℂ))]

private theorem reflected_nonneg {s : ℂ} (hs : s.re = 2) (ρ : NontrivialZetaZero) :
    0 ≤ (zetaLogDerivDifferenceSummand s (1 - s) ρ).re := by
  rw [zetaLogDerivDifferenceSummand_reflection_re, hs]
  apply mul_nonneg (Nat.cast_nonneg _)
  exact add_nonneg (div_nonneg (by linarith [ρ.re_lt_one]) (Complex.normSq_nonneg _))
    (div_nonneg (by linarith [ρ.zero_lt_re]) (Complex.normSq_nonneg _))

private theorem reflected_near {s : ℂ} (hs : s.re = 2) (ρ : NontrivialZetaZero)
    (hnear : |(ρ : ℂ).im - s.im| ≤ 1) :
    (analyticZetaZeroMultiplicity ρ : ℝ) / 5 ≤ (zetaLogDerivDifferenceSummand s (1 - s) ρ).re := by
  have hr := ρ.re_lt_one
  have hr' := ρ.zero_lt_re
  have ha : 0 < Complex.normSq (s - ρ) := by
    rw [Complex.normSq_apply, Complex.sub_re, hs]
    nlinarith [sq_nonneg ((s - ρ).im)]
  have hb : Complex.normSq (s - ρ) ≤ 5 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hs]
    obtain ⟨hm, hp⟩ := abs_le.mp hnear
    nlinarith
  have hc : 1 / 5 ≤ (s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ) := by
    rw [le_div_iff₀ ha]
    linarith
  rw [zetaLogDerivDifferenceSummand_reflection_re, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg hc
    (div_nonneg (by linarith) (Complex.normSq_nonneg _))) (Nat.cast_nonneg _)

/-- Counting with multiplicity, uniformly over all unit neighbourhoods up
to height four times the cutoff. -/
theorem zero_local : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ), 2 ≤ T → ∀ y : ℝ, |y| ≤ 4 * T →
    ∀ S : Finset NontrivialZetaZero, (∀ ρ ∈ S, |(ρ : ℂ).im - y| ≤ 1) →
      (∑ ρ ∈ S, (analyticZetaZeroMultiplicity ρ : ℝ)) ≤ C * log T := by
  obtain ⟨C, hC, hbound⟩ := xi_vertical
  refine ⟨10 * C, by positivity, ?_⟩
  intro T ht y hy S hS
  let s : ℂ := 2 + y * Complex.I
  have hs : s.re = 2 := by simp [s]
  have him : s.im = y := by simp [s]
  have hxi : riemannXi s ≠ 0 := by
    intro hz
    let ρ : NontrivialZetaZero := ⟨s, (riemannXi_eq_zero_iff_isNontrivialZetaZero s).mp hz⟩
    have hr : s.re < 1 := ρ.re_lt_one
    linarith
  have hsum : HasSum (fun ρ => (zetaLogDerivDifferenceSummand s (1 - s) ρ).re)
      (2 * logDeriv riemannXi s).re := Complex.reCLM.hasSum (hasSum_zetaLogDeriv_reflection hxi)
  have hu : (2 * logDeriv riemannXi s).re ≤ 2 * (C * log T) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hbound T ht s hs (by rw [him]; exact hy)) (by norm_num)
  have hb := (Finset.sum_le_sum (s := S) (fun ρ hρ =>
    reflected_near hs ρ (by rw [him]; exact hS ρ hρ))).trans
      ((sum_le_hasSum S (fun ρ _ => reflected_nonneg hs ρ) hsum).trans hu)
  rw [← Finset.sum_div] at hb
  linarith

end MillsMeasure.Prune
