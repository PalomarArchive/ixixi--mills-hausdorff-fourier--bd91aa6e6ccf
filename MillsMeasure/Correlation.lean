module

public import MillsMeasure.DerivativeTest

/-! Off-diagonal correlations in a single block of the longer variable. -/
@[expose] public noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace MillsMeasure

theorem reciprocal_sqrt_sum (h : ℕ) :
    (∑ i ∈ range h, 1 / √((i:ℝ)+1)) ≤ 2 * √h := by
  induction h with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_add_one]
    have ht : √(n:ℝ) ≤ √((n:ℝ)+1) := sqrt_le_sqrt (by linarith)
    have hs := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)
    have h₀ := sq_sqrt (show (0:ℝ) ≤ n by positivity)
    have h₁ := sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)
    have hc : 1 / √((n:ℝ)+1) ≤ 2 * √((n:ℝ)+1) - 2 * √(n:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

def correlation (D : Finset ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  ∑ d ∈ D, wave (f d j - f d i)

def rowCost (H : ℕ) (X Y : ℝ) := ((H:ℝ) * X + 2 * Y) * √H

variable {D : Finset ℕ} {f : ℕ → ℕ → ℝ} {H a : ℕ} {X Y : ℝ}

theorem correlation_row {h : ℕ} (hh : h ≤ H) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ j ∈ Ico (a+1) (a+1+h),
      ‖correlation D f a j‖ ≤ X * √((j:ℝ)-a) + Y / √((j:ℝ)-a)) :
    (∑ j ∈ Ico (a+1) (a+1+h), ‖correlation D f a j‖) ≤ rowCost H X Y := by
  refine (sum_le_sum hc).trans ?_
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  have he (i : ℕ) : (↑(a+1+i):ℝ) - a = (i:ℝ)+1 := by push_cast; ring
  simp only [he, sum_add_distrib]
  have hs : ∑ i ∈ range h, X * √((i:ℝ)+1) ≤ (H:ℝ) * (X * √H) := by
    refine (sum_le_card_nsmul _ _ (X * √H) (fun i hi => ?_)).trans ?_
    · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast
        (show i + 1 ≤ H from (mem_range.mp hi).trans_le hh))) hx
    · rw [card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
  have ht : ∑ i ∈ range h, Y / √((i:ℝ)+1) ≤ Y * (2 * √H) := by
    simp only [div_eq_mul_inv,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hy
    have he' := (reciprocal_sqrt_sum h).trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (Nat.cast_le.mpr hh)) (by norm_num))
    simpa only [one_div] using he'
  unfold rowCost
  linarith

theorem complex_square_add (z w : ℂ) :
    ‖z+w‖^2 = ‖z‖^2 + ‖w‖^2 + 2 * (w * conj z).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def term (f : ℕ → ℕ → ℝ) (b : ℕ → ℂ) (d i : ℕ) := b i * wave (f d i)

variable {b : ℕ → ℂ}

theorem cross_bound (hb : ∀ i, ‖b i‖ ≤ 1) (D : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (a : ℕ) (S : Finset ℕ) :
    (∑ d ∈ D, ((∑ j ∈ S, term f b d j) * conj (term f b d a)).re) ≤
      ∑ j ∈ S, ‖correlation D f a j‖ := by
  simp only [sum_mul,Complex.re_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  have he (d) : term f b d j * conj (term f b d a) =
      b j * conj (b a) * wave (f d j - f d a) := by
    rw [term,term,map_mul,sub_eq_add_neg,wave_add,wave_neg]
    ring
  simp only [he,← Complex.re_sum, ← mul_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans (hb a))

theorem block_energy (hb : ∀ i, ‖b i‖ ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {h : ℕ} (hh : h ≤ H)
    (hc : ∀ i ∈ Ico a (a+h), ∀ j ∈ Ico a (a+h), i < j →
      ‖correlation D f i j‖ ≤ X * √((j:ℝ)-i) + Y / √((j:ℝ)-i)) :
    (∑ d ∈ D, ‖∑ j ∈ Ico a (a+h), term f b d j‖^2) ≤
      (h:ℝ) * (D.card + 2 * rowCost H X Y) := by
  induction h generalizing a with
  | zero => simp
  | succ h ih =>
    have he : a + (h+1) = a+1+h := by omega
    rw [he] at hc ⊢
    have ht : Ico (a+1) (a+1+h) ⊆ Ico a (a+1+h) := Ico_subset_Ico_left (by omega)
    have h₀ : a ∈ Ico a (a+1+h) := mem_Ico.mpr ⟨le_rfl,by omega⟩
    have hu := ih (a := a+1) (by omega)
      (fun i hi j hj => hc i (ht hi) j (ht hj))
    have hr := (cross_bound hb D f a (Ico (a+1) (a+1+h))).trans
      (correlation_row (by omega : h ≤ H) hx hy
        (fun j hj => hc a h₀ j (ht hj) (mem_Ico.mp hj).1))
    have hd : ∑ d ∈ D, ‖term f b d a‖^2 ≤ (D.card:ℝ) := by
      simpa using (sum_le_card_nsmul D (fun d => ‖term f b d a‖^2) 1
        (fun d _ => by rw [term,norm_mul,norm_wave,mul_one]
                       exact pow_le_one₀ (norm_nonneg _) (hb a)))
    simp only [sum_eq_sum_Ico_succ_bot (show a < a+1+h by omega),complex_square_add,
      sum_add_distrib, ← mul_sum,Nat.cast_add_one]
    linarith

end MillsMeasure
