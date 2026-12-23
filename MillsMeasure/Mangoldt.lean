module

public import MillsMeasure.ShortGrid

/-! The dyadic weighted von Mangoldt estimate. The window may already
include a truncation and a normalized smooth amplitude. -/
@[expose] public noncomputable section
open Finset Real
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace MillsMeasure

def primeWave (s : Phase) (P : ℕ) (w : ℕ → ℂ) :=
  ∑ i ∈ Ico P (2*P), (Λ i:ℂ) * s.kernel w i

variable {s : Phase} {P k : ℕ} {Z L A : ℝ} {w : ℕ → ℂ}

theorem vaughan_sum {Q U : ℕ} (hu : U < Q) (P : ℕ) (s : Phase) (w : ℕ → ℂ) :
    let S := fun a : ArithmeticFunction ℝ => ∑ i ∈ Ico Q (2*P), (a i:ℂ) * s.kernel w i
    (∑ i ∈ Ico Q (2*P), (Λ i:ℂ) * s.kernel w i) = S (short U μ * ArithmeticFunction.log) -
      S (short U μ * short U Λ * ζ) + S ((long U μ * ζ) * long U Λ) := by
  dsimp only
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [vaughan_apply (U := U) (hu.trans_le (mem_Ico.mp hi).1),
    Complex.ofReal_add,Complex.ofReal_sub,add_mul,sub_mul]

namespace Phase.Middle

variable (h : s.Middle Z) (hp : Z^180 ≤ (P:ℝ))
include h hp

omit hp in
theorem cutoff : ⌊Z^36⌋₊ < ⌈Z^180⌉₊ := by
  have hz := h.zpos
  have he : Z^36 < Z^180 := pow_lt_pow_right₀ (by linarith [h.big]) (by decide)
  exact Nat.lt_ceil.mpr ((Nat.floor_le (by positivity)).trans_lt he)

theorem weighted_mangoldt (hk : 2*P = 2^k) (hw : RealWindow w (Z^180) Z L)
    (ha : 1 ≤ A) (hl : Real.log (2*P) ≤ A)
    (hd : ∀ i : ℕ, i < 2*P → (i.divisors.card:ℝ) ≤ A) :
    ‖∑ i ∈ Ico ⌈Z^180⌉₊ (2*P), (Λ i:ℂ) * s.kernel w i‖ ≤
      (800000*k*L + (k:ℝ)^2*2*(512/s.a + L)) * A^2 * Z^175 := by
  let U := ⌊Z^36⌋₊
  have hA : 0 < A := by linarith
  have hz := h.zpos
  have hu : (U:ℝ) ≤ Z^36 := Nat.floor_le (by positivity)
  have hlog (i : ℕ) (hi : i < 2*P) : Real.log i ≤ A := by
    rcases eq_or_ne i 0 with rfl | hi'
    · simpa using hA.le
    exact (log_le_log (by positivity) (by exact_mod_cast hi.le : (i:ℝ) ≤ 2*P)).trans hl
  have h₁ : ShortFactor (short U μ) Z A P := by
    intro i _
    refine ⟨(short_mu_bound U i).trans ha,fun hi => ?_⟩
    have ht : i ≤ U := le_of_not_gt fun ht => hi (short_of_lt ht _)
    exact (Nat.cast_le.mpr ht).trans (hu.trans (pow_le_pow_right₀ h.zone (by decide)))
  have h₂ : ShortFactor (short U μ * short U Λ) Z A P := by
    intro i hi
    refine ⟨(short_coeff_bound U U i).trans (hlog i hi),fun hi' => ?_⟩
    have ht : i ≤ U*U := le_of_not_gt fun ht => hi' (short_product ht _ _)
    have ht' : (i:ℝ) ≤ (U:ℝ)*U := by exact_mod_cast ht
    exact ht'.trans ((mul_self_le_mul_self (by positivity) hu).trans_eq (by ring))
  have h₃ : LongFactor (long U μ * ζ) Z A P := by
    intro i hi
    refine ⟨(long_mu_bound U i).trans (hd i hi),fun hi' => ?_⟩
    have ht : U < i := lt_of_not_ge fun ht => hi' (long_zeta_zero ht _)
    exact (Nat.lt_of_floor_lt ht).le
  have h₄ : LongFactor (long U Λ) Z A P := by
    intro i hi
    refine ⟨(long_mangoldt_bound U i).trans (hlog i hi),fun hi' => ?_⟩
    have ht : U < i := lt_of_not_ge fun ht => hi' (long_of_le ht _)
    exact (Nat.lt_of_floor_lt ht).le
  rw [vaughan_sum h.cutoff P]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (h.short_sum hp hw hA h₁ (log_smooth hl) hk)
      (h.short_sum hp hw hA h₂ (zeta_smooth P ha) hk)))
    (h.long_sum hp hw hA h₃ h₄ hk)).trans_eq ?_)
  ring

end Phase.Middle
end MillsMeasure
