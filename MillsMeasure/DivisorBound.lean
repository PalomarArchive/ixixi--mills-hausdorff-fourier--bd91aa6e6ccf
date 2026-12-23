module

public import MillsMeasure.Vaughan
public import MillsMeasure.Exponents
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! A uniform subpower bound for the coefficient of the bilinear sum. -/
@[expose] public noncomputable section
open Finset Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace MillsMeasure

private theorem product_power (S : Finset ℕ) (a : ℕ → ℕ) (ε : ℝ) :
    (∏ p ∈ S, ((p:ℝ)^ε)^(a p)) = ((↑(∏ p ∈ S, p ^ a p) : ℝ) ^ ε) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,ih,Nat.cast_mul,Nat.cast_pow,
      mul_rpow (by positivity) (by positivity),← rpow_mul_natCast (by positivity),
      mul_comm ε, rpow_natCast_mul (by positivity)]

private theorem small_factor {b : ℝ} (hb : 1 < b) (a : ℕ) :
    (a:ℝ)+1 ≤ (1 + 1/(b-1)) * b^a := by
  have ht := one_add_mul_le_pow (show -2 ≤ b-1 by linarith) a
  rw [add_sub_cancel] at ht
  have hs := (le_div_iff₀ (sub_pos.mpr hb)).mpr
    (show (a:ℝ) * (b-1) ≤ b^a by linarith)
  have hu := one_le_pow₀ hb.le (n := a)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  linarith

/-- The constant is independent of the integer and of the cutoff. -/
theorem divisor_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card:ℝ) ≤ C * (n:ℝ)^ε := by
  obtain ⟨T,hT⟩ := exists_nat_gt ((2:ℝ)^(1/ε))
  let b := (2:ℝ)^ε
  have hb : 1 < b := one_lt_rpow (by norm_num) hε
  let C := 1 + 1/(b-1)
  have hc : 1 ≤ C := le_add_of_nonneg_right (by have := sub_pos.mpr hb; positivity)
  refine ⟨C^T,one_le_pow₀ hc, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zero_rpow hε.ne']
  let a : ℕ → ℕ := n.factorization
  have hp (p : ℕ) (h : p ∈ n.primeFactors) :
      ((a p:ℝ)+1) ≤ (if p < T then C else 1) * ((p:ℝ)^ε)^(a p) := by
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
    split
    · exact (small_factor hb (a p)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (rpow_le_rpow (by norm_num) h₂ hε.le) _) (zero_le_one.trans hc))
    · rename_i ht
      have ht' : (2:ℝ) ≤ (p:ℝ)^ε := by
        have hpp := rpow_le_rpow (by positivity)
          (hT.le.trans (Nat.cast_le.mpr (le_of_not_gt ht))) hε.le
        rwa [← rpow_mul (by norm_num),one_div,inv_mul_cancel₀ hε.ne',rpow_one] at hpp
      rw [one_mul]
      exact (show ((a p:ℝ)+1) ≤ (2:ℝ)^(a p) by exact_mod_cast
        (Nat.lt_two_pow_self (n := a p) : a p + 1 ≤ 2 ^ a p)).trans
        (pow_le_pow_left₀ (by norm_num) ht' _)
  rw [Nat.card_divisors hn,Nat.cast_prod]
  push_cast
  refine (prod_le_prod₀ (fun p _ => by positivity) hp).trans ?_
  rw [prod_mul_distrib,← prod_filter,prod_const,product_power]
  have he : (∏ p ∈ n.primeFactors, p ^ a p) = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [he]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc ?_) (by positivity)
  simpa using card_le_card (show n.primeFactors.filter (· < T) ⊆ range T from
    fun _ h => mem_range.mpr (mem_filter.mp h).2)

theorem bilinear_coeff_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ U n : ℕ, |(long U μ * ζ) n| ≤ C * (n:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := divisor_bound hε
  exact ⟨C,hC,fun U n => (long_mu_bound U n).trans (h n)⟩

end MillsMeasure
