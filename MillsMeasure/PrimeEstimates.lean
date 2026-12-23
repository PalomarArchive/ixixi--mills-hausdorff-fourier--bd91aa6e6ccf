module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The numerical endpoint input of Chen, §2. This file does not import
a proof of Schoenfeld's estimate. In particular it is never postulated. -/
@[expose] public noncomputable section
open Real Chebyshev Finset
namespace MillsMeasure

def SchoenfeldInput : Prop :=
  ∀ x : ℝ, 366 / 5 ≤ x → |psi x - x| < √x * (log x)^2 / (8 * π)

theorem theta_error (h : SchoenfeldInput) {x : ℝ} (hx : 366/5 ≤ x) :
    |theta x - x| ≤ 3 * √x * (log x)^2 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 := one_pos.trans_le hx1
  have hl : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr (by linarith [exp_one_lt_three])
  have hψ := (h x hx).le.trans (div_le_self (by positivity) (by linarith [pi_gt_three]))
  have hθ := psi_sub_theta_le hx1
  have he : 2 * √x * log x ≤ 2 * √x * (log x)^2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hl (by decide)) (by positivity)
  rw [abs_le] at hψ ⊢
  constructor <;> linarith [theta_le_psi x]

theorem theta_interval (h : SchoenfeldInput) {x y : ℝ} (hx : 366/5 ≤ x) (hxy : x ≤ y) :
    |theta y - theta x - (y - x)| ≤ 6 * √y * (log y)^2 := by
  have hx1 : 1 ≤ x := by linarith
  have hi : 3 * √x * (log x)^2 ≤ 3 * √y * (log y)^2 := by
    have := log_nonneg hx1
    have := one_pos.trans_le hx1
    gcongr
  have ha := abs_le.mp ((theta_error h hx).trans hi)
  have hb := abs_le.mp (theta_error h (hx.trans hxy))
  rw [abs_le]
  constructor <;> linarith

/-- Prime labels in the real interval (x,y]. -/
def intervalPrimes (x y : ℝ) := Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊

theorem log_weight_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (intervalPrimes x y).card * log x ≤ theta y - theta x ∧
    theta y - theta x ≤ (intervalPrimes x y).card * log y := by
  have he : theta y - theta x = ∑ p ∈ intervalPrimes x y, log p := by
    rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE, sub_eq_iff_eq_add]
    exact (sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hxy))).symm
  have hmem (p : ℕ) (hp : p ∈ intervalPrimes x y) : x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
    obtain ⟨hpy, hpx⟩ := mem_sdiff.mp hp
    obtain ⟨hy, hpr⟩ := Nat.mem_primesLE.mp hpy
    exact ⟨Nat.lt_of_floor_lt (lt_of_not_ge fun hle => hpx (Nat.mem_primesLE.mpr ⟨hle,hpr⟩)),
      (Nat.le_floor_iff (hx.trans_le hxy).le).mp hy⟩
  rw [he, ← nsmul_eq_mul, ← nsmul_eq_mul, ← sum_const, ← sum_const]
  constructor
  · exact sum_le_sum fun p hp => log_le_log hx (hmem p hp).1.le
  · exact sum_le_sum fun p hp => log_le_log (hx.trans (hmem p hp).1) (hmem p hp).2

/-- A two-sided count with explicit endpoint error, also on subintervals.
Neither x nor y is assumed to be an integer. -/
theorem prime_count_bounds (h : SchoenfeldInput) {x y : ℝ} (hx : 366/5 ≤ x) (hxy : x ≤ y) :
    (y - x - 6 * √y * (log y)^2) / log y ≤ (intervalPrimes x y).card ∧
    (intervalPrimes x y).card ≤ (y - x + 6 * √y * (log y)^2) / log x := by
  have hx1 : 1 < x := by linarith
  have ht := abs_le.mp (theta_interval h hx hxy)
  have hw := log_weight_bounds (one_pos.trans hx1) hxy
  rw [div_le_iff₀ (log_pos (hx1.trans_le hxy)), le_div_iff₀ (log_pos hx1)]
  constructor <;> linarith

end MillsMeasure
