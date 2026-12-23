module

public import MillsMeasure.PowerSaving

/-! Choosing an integer block length without losing the saving in either
the diagonal or the off-diagonal term. -/
@[expose] public noncomputable section
open Real
namespace MillsMeasure.Phase.Middle

variable {s : Phase} {Z M N : ℝ} (h : s.Middle Z)
include h

theorem room {c : ℝ} {i j : ℕ} (hc : c ≤ 128) (hij : i < j) : c*Z^i ≤ Z^j := by
  have hz := h.zpos
  calc
    _ ≤ Z*Z^i := mul_le_mul_of_nonneg_right (hc.trans h.big) (by positivity)
    _ = Z^(i+1) := by ring
    _ ≤ _ := pow_le_pow_right₀ h.zone hij

theorem candidates (r : s.Box (Z^180) M N) (hl : Z^36 ≤ 2*M) (hu : M ≤ 2*Z^90) :
    let F := s.size (Z^180)
    let t := min (N/Z^65) (N*M^2/(F*Z^20))
    2*Z^10 ≤ t ∧ Z^20*N ≤ F*t := by
  have hz := h.zpos
  have hm := r.mp
  have hn := r.np
  have hf := h.toValid.size_pos
  have h₀ : Z^180 ≤ 4*M*N := by linarith [r.lower]
  have h₁ : 2*Z^10 ≤ N/Z^65 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 8*Z^90 by positivity)
    calc
      _ = 16*Z^165 := by ring
      _ ≤ Z^180 := h.room (by norm_num) (by decide)
      _ ≤ _ := h₀.trans (by nlinarith)
  have h₂ : 2*Z^10 ≤ N*M^2/(s.size (Z^180)*Z^20) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8 by norm_num)
    calc
      _ ≤ 8*(2*Z^10*(Z^185*Z^20)) := by have := h.hi; gcongr
      _ = 16*Z^215 := by ring
      _ ≤ Z^216 := h.room (by norm_num) (by decide)
      _ = Z^180*Z^36 := by ring
      _ ≤ (4*M*N)*(2*M) := mul_le_mul h₀ hl (by positivity) (by positivity)
      _ = _ := by ring
  have h₃ : Z^20*N ≤ s.size (Z^180) * (N/Z^65) := by
    field_simp
    exact h.lo
  have h₄ : Z^20*N ≤ s.size (Z^180) * (N*M^2/(s.size (Z^180)*Z^20)) := by
    field_simp
    have ht := pow_le_pow_left₀ (by positivity) hl 2
    nlinarith only [ht,h.room (c := 4) (i := 40) (j := 72) (by norm_num) (by decide)]
  exact ⟨le_min h₁ h₂,by rw [mul_min_of_nonneg _ _ hf.le]; exact le_min h₃ h₄⟩

theorem length (r : s.Box (Z^180) M N) (hl : Z^36 ≤ 2*M) (hu : M ≤ 2*Z^90) :
    ∃ H : ℕ, Z^10 ≤ H ∧ H*Z^65 ≤ N ∧
      s.a*Z^10/2 ≤ √(s.rate (Z^180) N * H) ∧
      √(s.rate (Z^180) N * H) ≤ M/Z^10 := by
  let F := s.size (Z^180)
  let t := min (N/Z^65) (N*M^2/(F*Z^20))
  let H := ⌊t⌋₊
  have hz := h.zpos
  have hm := r.mp
  have hn := r.np
  have hf : 0 < F := h.toValid.size_pos
  have ha := h.ap
  have h₀ : 2*Z^10 ≤ t ∧ Z^20*N ≤ F*t := h.candidates r hl hu
  have ht := (one_le_pow₀ h.zone (n := 10))
  have hh : t ≤ 2*H := by
    have hh' : t < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [h₀.1]
  have hh' : (H:ℝ) ≤ t := Nat.floor_le (by linarith [h₀.1])
  have hc := le_min_iff.mp hh'
  refine ⟨H,by linarith [h₀.1],(le_div_iff₀ (by positivity)).mp hc.1,?_,?_⟩
  · apply le_sqrt_of_sq_le
    rw [rate,div_mul_eq_mul_div,le_div_iff₀ hn]
    change _ ≤ s.a * F * H
    have h₁ := h₀.2.trans (mul_le_mul_of_nonneg_left hh hf.le)
    calc
      _ = s.a * (s.a * (Z^20*N)) / 4 := by ring
      _ ≤ s.a * (1 * (F * (2*H))) / 4 := by have := h.al; gcongr
      _ ≤ _ := by nlinarith [show 0 < (H:ℝ) by linarith [h₀.1],
        show 0 ≤ s.a*F*(H:ℝ) by positivity]
  · rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have h₂ := (le_div_iff₀ (by positivity)).mp hc.2
    rw [rate]
    change s.a * F / N * (H:ℝ) ≤ _
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₂ ha.le,
      mul_le_mul_of_nonneg_right h.al (show 0 ≤ N*M^2 by positivity)]

end MillsMeasure.Phase.Middle
