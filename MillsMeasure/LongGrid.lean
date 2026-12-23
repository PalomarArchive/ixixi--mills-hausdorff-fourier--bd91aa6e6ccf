module

public import MillsMeasure.Grid

/-! Dyadic summation of the term with two long factors. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

def cutCoeff (a : ArithmeticFunction ℝ) (D : Finset ℕ) (A : ℝ) (i : ℕ) : ℂ :=
  if i ∈ D then ↑(a i / A) else 0

theorem cut_bound {a : ArithmeticFunction ℝ} {D : Finset ℕ} {A : ℝ}
    (hA : 0 < A) (ha : ∀ i ∈ D, |a i| ≤ A) (i : ℕ) : ‖cutCoeff a D A i‖ ≤ 1 := by
  by_cases h : i ∈ D
  · simp only [cutCoeff,h,↓reduceIte,Complex.norm_real,norm_eq_abs,abs_div,abs_of_pos hA]
    exact (div_le_one hA).mpr (ha i h)
  · simp [cutCoeff,h]

variable {s : Phase} {w : ℕ → ℂ} {a b : ArithmeticFunction ℝ} {Z L A : ℝ}
    {P m N : ℕ}

theorem rescale_grid (hA : 0 < A) (s : Phase) (w : ℕ → ℂ) (a b : ArithmeticFunction ℝ)
    (m N : ℕ) :
    gridSum s w a b (Ico m (2*m)) (Ico N (2*N)) =
      (A:ℂ)^2 * bilinear (Ico m (2*m)) N (2*N) (cutCoeff a (Ico m (2*m)) A)
        (cutCoeff b (Ico N (2*N)) A) w s.grid := by
  have : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [bilinear,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  simp only [Phase.kernel,Phase.grid,Phase.value,term,cutCoeff,hd,hn,↓reduceIte,
    Nat.cast_mul,mul_one,Complex.ofReal_div]
  field_simp

theorem grid_witness {D E : Finset ℕ}
    (hn : gridSum s w a b D E ≠ 0) :
    ∃ d ∈ D, ∃ n ∈ E, a d ≠ 0 ∧ b n ≠ 0 ∧ w (d*n) ≠ 0 := by
  by_contra! h
  apply hn
  refine sum_eq_zero fun d hd => sum_eq_zero fun n hn => ?_
  by_cases ha : a d = 0
  · simp [ha]
  by_cases hb : b n = 0
  · simp [hb]
  simp [Phase.kernel,h d hd n hn ha hb]

def LongFactor (a : ArithmeticFunction ℝ) (Z A : ℝ) (P : ℕ) : Prop :=
  ∀ i : ℕ, i < 2*P → |a i| ≤ A ∧ (a i ≠ 0 → Z^36 ≤ i)

namespace Phase.Middle

variable (h : s.Middle Z) (hp : Z^180 ≤ (P:ℝ)) (hw : RealWindow w (Z^180) Z L)
    (hA : 0 < A) (ha : LongFactor a Z A P) (hb : LongFactor b Z A P)
include h hp hw hA ha hb

omit hp in
theorem rectangle (hm : 2*m ≤ 2*P) (hn : 2*N ≤ 2*P) (hle : m ≤ N) :
    ‖gridSum s w a b (Ico m (2*m)) (Ico N (2*N))‖ ≤
      2*A^2*(512/s.a+L)*Z^175 := by
  have hz := h.zpos
  have h₀ := h.ap
  have hL : 0 < L := by linarith [hw.one]
  by_cases he : gridSum s w a b (Ico m (2*m)) (Ico N (2*N)) = 0
  · rw [he,norm_zero]; positivity
  obtain ⟨d,hd,n,hn',had,_,hwn⟩ := grid_witness he
  obtain ⟨hd₀,hd₁⟩ := mem_Ico.mp hd
  obtain ⟨hn₀,hn₁⟩ := mem_Ico.mp hn'
  obtain ⟨hl,hu⟩ := hw.support _ hwn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn'' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hl' : Z^180 ≤ 2*m*(2*N:ℝ) := hl.trans (by exact_mod_cast Nat.mul_le_mul hd₁.le hn₁.le)
  have hu' : (m:ℝ)*N ≤ 2*Z^180 := le_trans (by exact_mod_cast Nat.mul_le_mul hd₀ hn₀) hu.le
  have r : s.Box (Z^180) m N :=
    ⟨h.toValid,hm',hn'',by linarith,by linarith⟩
  have h₁ := (ha d (hd₁.trans_le hm)).2 had
  have h₂ : (m:ℝ) ≤ 2*Z^90 := by
    have hle' : (m:ℝ) ≤ N := by exact_mod_cast hle
    nlinarith only [mul_le_mul_of_nonneg_left hle' hm'.le,r.upper,
      pow_pos hz 90,show (0:ℝ) ≤ Z^180 by positivity]
  have he' := h.typeII r (h₁.trans (by exact_mod_cast hd₁.le)) h₂
    (cut_bound hA (D := Ico m (2*m)) (fun i hi => (ha i ((mem_Ico.mp hi).2.trans_le hm)).1))
    (cut_bound hA (D := Ico N (2*N)) (fun i hi => (hb i ((mem_Ico.mp hi).2.trans_le hn)).1))
    (fun i hi => by simp [cutCoeff,hi.not_gt]) hw.norm hL.le
    (le_trans (le_add_of_nonneg_left zero_le_one) (hw.cost _))
  rw [rescale_grid hA,norm_mul,norm_pow,Complex.norm_real,norm_eq_abs,abs_of_pos hA]
  refine (mul_le_mul_of_nonneg_left he' (sq_nonneg _)).trans ?_
  calc
    _ = A^2*(512/s.a+L)*(m*N:ℝ)/Z^5 := by ring
    _ ≤ A^2*(512/s.a+L)*(2*Z^180)/Z^5 := by have := r.upper; gcongr
    _ = _ := by field_simp

theorem long_sum {k : ℕ} (hk : 2*P = 2^k) :
    ‖∑ i ∈ Ico ⌈Z^180⌉₊ (2*P), ((a*b) i : ℂ) * s.kernel w i‖ ≤
      (k:ℝ)^2*(2*A^2*(512/s.a+L)*Z^175) := by
  have ht (i : ℕ) (hi : i ∈ range k) : 2*2^i ≤ 2*P := by
    rw [hk,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (mem_range.mp hi)
  rw [grid_eq hp hw,hk,dyadic_double]
  let C := 2*A^2*(512/s.a+L)*Z^175
  have hu (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) :
      ‖gridSum s w a b (Ico (2^i) (2*2^i)) (Ico (2^j) (2*2^j))‖ ≤ C := by
    rcases le_total (2^i:ℕ) (2^j) with hl | hl
    · exact h.rectangle hw hA ha hb (ht i hi) (ht j hj) hl
    · rw [grid_swap]
      exact h.rectangle hw hA hb ha (ht j hj) (ht i hi) hl
  refine (norm_sum_le_of_le _ (n := fun _ => ∑ _j ∈ range k, C)
    fun i hi => norm_sum_le_of_le _ (hu i hi)).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,C]
  ring

end Phase.Middle
end MillsMeasure
