module

public import MillsMeasure.TypeI
public import MillsMeasure.TypeII

/-! Write Z = P^(1/180). This clears the denominators in the exponent
comparisons, leaving a saving of Z^5 and a cutoff Z^36. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure.Phase

structure Middle (s : Phase) (Z : ℝ) : Prop extends s.Valid (Z^180) where
  big : 128 ≤ Z
  lo : Z^85 ≤ s.size (Z^180)
  hi : s.size (Z^180) ≤ Z^185

namespace Middle
variable {s : Phase} {Z d M L : ℝ} (h : s.Middle Z)
include h

theorem zpos : 0 < Z := by linarith [h.big]
theorem zone : 1 ≤ Z := by linarith [h.big]

theorem typeI {l u : ℕ} {w : ℕ → ℂ}
    (hm : Z^108 ≤ M) (hd : 0 < d) (hp : M*d = Z^180)
    (hl : M/2 ≤ l) (hu : (u:ℝ) ≤ 4*M) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hc : 1 ≤ L) (hj : 1 + jumps w (Ico l u) ≤ L*Z^60) :
    ‖∑ i ∈ Ico l u, w i * wave (s.value i d)‖ ≤ 200000*L*M/Z^5 := by
  have hz := h.zpos
  have h₁ := h.zone
  have hf := h.toValid.size_pos
  have hm₀ : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hL : 0 < L := by linarith
  have hF := h.lo
  rcases le_total (16*s.size (Z^180)) M with hs | hs
  · refine (h.toValid.small_derivative hm₀ hd hp hl hu hw hs).trans ?_
    refine (mul_le_mul hj (div_le_div_of_nonneg_left (by positivity) (by positivity) hF)
      (by positivity) (by positivity)).trans ?_
    field_simp
    nlinarith [one_le_pow₀ h₁ (n := 20)]
  · refine (h.toValid.large_derivative hm₀ hd hp hl hu hw hs
      (by positivity : 0 < 1/Z^5) (by rw [div_le_iff₀ (by positivity),one_mul]; exact
        (one_le_pow₀ h₁))).trans ?_
    have ht : jumps w (Ico l u) * (4/(1/Z^5)) ≤ 4*L*M/Z^5 := by
      have hj' : jumps w (Ico l u) ≤ L*Z^60 := by linarith
      refine (mul_le_mul_of_nonneg_right hj' (by positivity)).trans ?_
      field_simp
      exact (pow_le_pow_right₀ h₁ (by decide : 70 ≤ 108)).trans hm
    have ht' : 288*s.size (Z^180)/(M*(1/Z^5)) ≤ 288*M/Z^5 := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.hi
        (by norm_num)) (by positivity)).trans ?_
      field_simp
      exact (pow_le_pow_right₀ h₁ (by decide : 195 ≤ 216)).trans
        (by simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hm 2)
    refine (add_le_add (add_le_add ht ht') le_rfl).trans ?_
    field_simp
    linarith

end Middle
end MillsMeasure.Phase
