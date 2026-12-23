module

public import MillsMeasure.Window

/-! Discrepancy on partial intervals and the cost of replacing the shifted
prime weight by the von Mangoldt function. -/
@[expose] public noncomputable section
open Finset Real Chebyshev
open scoped ArithmeticFunction
namespace MillsMeasure

def primeLog (v : ℝ) (i : ℕ) := if i.Prime then log ((i:ℝ)+v) else 0

theorem log_shift {x v : ℝ} (hx : 0 < x) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    |log (x+v) - log x| ≤ 1 / x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hx (by linarith))),
    ← log_div (by positivity) hx.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

theorem higher_powers (i : ℕ) : 0 ≤ Λ i - primeLog 0 i := by
  by_cases h : i.Prime
  · simp [primeLog,h,ArithmeticFunction.vonMangoldt_apply_prime h]
  · simp [primeLog,h]

theorem shift_total {P : ℕ} (hp : 0 < P) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (∑ i ∈ Ico P (2*P), |primeLog v i - Λ i|) ≤ 1 + 2 * √(2*P) * log (2*P) := by
  have h (i) (hi : i ∈ Ico P (2*P)) :
      |primeLog v i - Λ i| ≤ 1/(P:ℝ) + (Λ i - primeLog 0 i) := by
    have hl : (P:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have h₀ : 0 < (i:ℝ) := lt_of_lt_of_le (by positivity) hl
    refine (abs_sub_le _ (primeLog 0 i) _).trans ?_
    rw [abs_sub_comm (primeLog 0 i),abs_of_nonneg (higher_powers i)]
    refine add_le_add ?_ le_rfl
    by_cases hh : i.Prime
    · simp only [primeLog,hh,↓reduceIte,add_zero]
      exact (log_shift h₀ hv hv').trans (one_div_le_one_div_of_le (by positivity) hl)
    · simp [primeLog,hh]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*P-P=P by omega,
    mul_one_div_cancel (by positivity : (P:ℝ) ≠ 0)]
  refine add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg
    (t := Icc 0 (2*P)) (fun i hi => mem_Icc.mpr ⟨Nat.zero_le _,(mem_Ico.mp hi).2.le⟩)
    (fun i _ _ => higher_powers i)).trans ?_)
  rw [sum_sub_distrib]
  have he := psi_sub_theta_le (show (1:ℝ) ≤ 2*P by exact_mod_cast (show 1 ≤ 2*P by omega))
  rw [psi_eq_sum_Icc,theta_eq_sum_Icc,← Nat.cast_ofNat (n := 2) (R := ℝ),
    ← Nat.cast_mul,Nat.floor_natCast,sum_filter] at he
  push_cast at he
  simpa [primeLog] using he

theorem psi_segment {P u : ℕ} (hp : 0 < P) (hu : P ≤ u) :
    ∑ i ∈ Ico P u, Λ i = psi (↑(u-1:ℕ)) - psi (↑(P-1:ℕ)) := by
  have he (n : ℕ) (hn : 0 < n) : psi (↑(n-1:ℕ)) = ∑ i ∈ Ico 0 n, Λ i := by
    rw [psi_eq_sum_Icc,Nat.floor_natCast]
    exact sum_congr (by ext; simp; omega) (by intros; rfl)
  rw [he P hp, he u (hp.trans_le hu),eq_sub_iff_add_eq,add_comm,
    sum_Ico_consecutive _ (Nat.zero_le P) hu]

theorem psi_discrepancy (hs : SchoenfeldInput) {P u : ℕ}
    (hp : 75 ≤ P) (hl : P ≤ u) (hu : u ≤ 2*P) :
    ‖∑ i ∈ Ico P u, ((Λ i:ℂ)-1)‖ ≤ 2 * √(2*P) * (log (2*P))^2 := by
  have h (n : ℕ) (hn : P ≤ n) (hn' : n ≤ 2*P) :
      |psi (↑(n-1:ℕ)) - ↑(n-1:ℕ)| ≤ √(2*P) * (log (2*P))^2 := by
    have ht : 366/5 ≤ (↑(n-1:ℕ):ℝ) := by
      have : (74:ℝ) ≤ ↑(n-1:ℕ) := by exact_mod_cast (show 74 ≤ n-1 by omega)
      linarith
    have ht' : (↑(n-1:ℕ):ℝ) ≤ 2*P := by exact_mod_cast (show n-1 ≤ 2*P by omega)
    refine ((hs _ ht).le.trans (div_le_self (by positivity) (by linarith [pi_gt_three]))).trans ?_
    have := log_nonneg (show 1 ≤ (↑(n-1:ℕ):ℝ) by linarith)
    gcongr
  have hlo := abs_le.mp (h P le_rfl (by omega))
  have hhi := abs_le.mp (h u hl hu)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico,← Complex.ofReal_sum,
    ← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
    psi_segment (by omega) hl,Nat.cast_sub hl,abs_le]
  push_cast [Nat.cast_sub (show 1 ≤ P by omega),Nat.cast_sub (show 1 ≤ u by omega)] at *
  constructor <;> linarith

end MillsMeasure
