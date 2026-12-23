module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-! The Dirichlet convolution identity, support and size of the three
coefficients that remain on a dyadic interval above the cutoff. -/
@[expose] public noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace MillsMeasure

def short (U : ℕ) (a : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then a n else 0, by simp⟩

def long (U : ℕ) (a : ArithmeticFunction ℝ) := a - short U a

theorem short_of_lt {U n : ℕ} (hn : U < n) (a : ArithmeticFunction ℝ) :
    short U a n = 0 := ite_eq_right hn.not_ge

theorem long_of_le {U n : ℕ} (hn : n ≤ U) (a : ArithmeticFunction ℝ) :
    long U a n = 0 := by
  change a n - (if n ≤ U then a n else 0) = 0
  simp [hn]

theorem short_product {U V n : ℕ} (hn : U * V < n) (a b : ArithmeticFunction ℝ) :
    (short U a * short V b) n = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun ⟨d,m⟩ hdm => ?_
  have hd : d * m = n := (Nat.mem_divisorsAntidiagonal.mp hdm).1
  by_cases h : d ≤ U
  · have hm : V < m := lt_of_not_ge fun hh => hn.not_ge (hd ▸ Nat.mul_le_mul h hh)
    exact mul_eq_zero_of_right _ (short_of_lt hm _)
  · exact mul_eq_zero_of_left (short_of_lt (lt_of_not_ge h) _) _

theorem long_zeta_zero {U n : ℕ} (h : n ≤ U) (a : ArithmeticFunction ℝ) :
    (long U a * ζ) n = 0 := by
  rw [coe_mul_zeta_apply]
  exact sum_eq_zero fun _ hd => long_of_le ((Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans h) _

theorem vaughan (U V : ℕ) :
    Λ = short V Λ + short U μ * ArithmeticFunction.log -
      (short U μ * short V Λ) * ζ + (long U μ * ζ) * long V Λ := by
  have h : long U μ * ζ = 1 - short U μ * ζ := by
    rw [long,sub_mul,coe_moebius_mul_coe_zeta]
  rw [h,← vonMangoldt_mul_zeta,long]
  ring

theorem vaughan_apply {n U V : ℕ} (h : V < n) :
    Λ n = (short U μ * ArithmeticFunction.log) n - (short U μ * short V Λ * ζ) n +
       ((long U μ * ζ) * long V Λ) n := by
  have he := congrArg (fun f : ArithmeticFunction ℝ => f n) (vaughan U V)
  change Λ n = short V Λ n + _ - _ + _ at he
  rw [short_of_lt h,zero_add] at he
  exact he

theorem short_mu_bound (U n : ℕ) : |short U μ n| ≤ 1 := by
  change |if n ≤ U then (μ n : ℝ) else 0| ≤ 1
  split
  · exact_mod_cast (abs_moebius_le_one (n := n))
  · simp

theorem long_mu_bound (U n : ℕ) : |(long U μ * ζ) n| ≤ n.divisors.card := by
  rw [coe_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (d : ℕ) : |long U μ d| ≤ 1 := by
    rcases le_or_gt d U with hd | hd
    · simp [long_of_le hd]
    · change |((μ : ArithmeticFunction ℝ) d - short U μ d)| ≤ 1
      rw [short_of_lt hd,sub_zero,intCoe_apply]
      exact_mod_cast (abs_moebius_le_one (n := d))
  simpa using (sum_le_sum (s := n.divisors) fun d _ => h d)

theorem short_mangoldt_bound (U n : ℕ) : |short U Λ n| ≤ Λ n := by
  change |if n ≤ U then Λ n else 0| ≤ Λ n
  split <;> simp [abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]

theorem long_mangoldt_bound (U n : ℕ) : |long U Λ n| ≤ Real.log n := by
  refine le_trans ?_ vonMangoldt_le_log
  rcases le_or_gt n U with h | h
  · simp [long_of_le h]
  · change |Λ n - short U Λ n| ≤ _
    rw [short_of_lt h,sub_zero,abs_of_nonneg vonMangoldt_nonneg]

theorem short_coeff_bound (U V n : ℕ) :
    |(short U μ * short V Λ) n| ≤ Real.log n := by
  have he : Real.log n = ((ζ : ArithmeticFunction ℝ) * Λ) n := by
    rw [zeta_mul_vonMangoldt,log_apply]
  rw [he,mul_apply,mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ⟨d,m⟩ hdm => ?_)
  have hd : d ≠ 0 := left_ne_zero_of_mul
    (show d * m ≠ 0 by rw [(Nat.mem_divisorsAntidiagonal.mp hdm).1]
                       exact (Nat.mem_divisorsAntidiagonal.mp hdm).2)
  rw [abs_mul,natCoe_apply,zeta_apply_ne hd,Nat.cast_one]
  exact mul_le_mul (short_mu_bound _ _) (short_mangoldt_bound _ _) (abs_nonneg _) zero_le_one

end MillsMeasure
