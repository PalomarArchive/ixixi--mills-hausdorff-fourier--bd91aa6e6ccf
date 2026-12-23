module

public import MillsMeasure.ScaledPhase

/-! The phase difference on the shorter side of a bilinear rectangle. -/
@[expose] public noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace MillsMeasure.Phase

structure Box (s : Phase) (P M N : ℝ) : Prop extends s.Valid P where
  mp : 0 < M
  np : 0 < N
  lower : P/4 ≤ M*N
  upper : M*N ≤ 2*P

def rate (s : Phase) (P N : ℝ) := s.a * s.size P / N

namespace Box

variable {s : Phase} {P M N x y : ℝ} (h : s.Box P M N)
include h

theorem rate_pos : 0 < s.rate P N := div_pos (mul_pos h.ap h.toValid.size_pos) h.np

theorem domain (hx : x ∈ Set.Icc M (2*M)) (hy : y ∈ Set.Icc N (3*N)) :
    P/4 ≤ x*y ∧ x*y ≤ 16*P := by
  have hm := h.mp
  have hn := h.np
  have hx₀ := hm.trans_le hx.1
  have hy₀ := hn.trans_le hy.1
  exact ⟨h.lower.trans (mul_le_mul hx.1 hy.1 hn.le hx₀.le),
    (mul_le_mul hx.2 hy.2 hy₀.le (by positivity)).trans (by nlinarith [h.upper,h.pos])⟩

theorem mixed (hx : x ∈ Set.Icc M (2*M)) (hy : y ∈ Set.Icc N (3*N)) :
    (0 ≤ s.dyx x y ∧ s.dyx x y ≤ 4 * s.rate P N / M) ∧
    s.rate P N / (16384 * M^2) ≤ -s.dyxx x y := by
  have hm := h.mp
  have hn := h.np
  have hx₀ := hm.trans_le hx.1
  have hy₀ := hn.trans_le hy.1
  have ha := h.ap
  have hf := h.toValid.size_pos
  obtain ⟨hl,hu⟩ := h.domain hx hy
  obtain ⟨_,_,⟨hp,hq⟩,hr⟩ := h.toValid.product_bounds hl hu
  have hp' := (nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hp hy₀) hx₀)
  have hs : 0 ≤ -s.dyxx x y := nonneg_of_mul_nonneg_left
    (nonneg_of_mul_nonneg_left (le_trans (by positivity) hr) hy₀) (by positivity)
  refine ⟨⟨hp',?_⟩,?_⟩
  · rw [rate]
    field_simp
    have ht : s.dyx x y * M * N ≤ s.dyx x y * x * y :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx.1 hp') hy.1 hn.le (by positivity)
    linarith
  · have ht : -s.dyxx x y * x^2 * y ≤ -s.dyxx x y * (2*M)^2 * (3*N) := by
      gcongr
      · exact hx.2
      · exact hy.2
    rw [rate]
    field_simp
    nlinarith only [hr.trans ht, mul_pos ha hf]

theorem diff_bounds (hx : x ∈ Set.Icc M (2*M))
    {i j : ℝ} (hi : N ≤ i) (hj : j ≤ 3*N) (hij : i ≤ j) :
    |s.dx x i - s.dx x j| ≤ 4 * (s.rate P N * (j-i)) / M ∧
    (s.rate P N * (j-i)) / (16384 * M^2) ≤ s.dxx x i - s.dxx x j := by
  have hd (y : ℝ) (hy : y ∈ Set.Icc i j) : 0 < x*y + s.v :=
    h.toValid.shifted (h.domain hx ⟨hi.trans hy.1,hy.2.trans hj⟩).1
  obtain ⟨a,ha,he⟩ := real_increment hij (fun t ht => s.deriv_yx (hd t ht))
  obtain ⟨b,hb,he'⟩ := real_increment hij (fun t ht => s.deriv_yxx (hd t ht))
  obtain ⟨hp,hq⟩ := (h.mixed hx (y := a) ⟨hi.trans ha.1,ha.2.trans hj⟩).1
  have hr := (h.mixed hx (y := b) ⟨hi.trans hb.1,hb.2.trans hj⟩).2
  have ht := sub_nonneg.mpr hij
  rw [abs_sub_comm,he,abs_of_nonneg (mul_nonneg hp ht)]
  constructor
  · exact (mul_le_mul_of_nonneg_right hq ht).trans_eq (by ring)
  · rw [mul_comm (s.rate P N),mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hr ht).trans_eq (by linarith)

end Box
end MillsMeasure.Phase
