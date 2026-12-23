module

public import MillsMeasure.Phase

/-! Uniform bounds in a rectangle containing a dyadic block. -/
@[expose] public noncomputable section
open Real
namespace MillsMeasure.Phase

structure Valid (s : Phase) (P : ℝ) : Prop where
  pos : 0 < P
  ap : 0 < s.a
  al : s.a ≤ 1
  freq : 0 < s.ξ
  vn : 0 ≤ s.v
  vl : s.v ≤ 1
  large : 16 ≤ s.a * P

namespace Valid
variable {s : Phase} {P x y : ℝ} (h : s.Valid P)
include h

theorem size_pos : 0 < s.size P := mul_pos (mul_pos h.ap h.freq) (rpow_pos_of_pos h.pos _)

theorem size_compare {z : ℝ} (hl : P/4 ≤ z) (hu : z ≤ 32*P) :
    s.size P / 32 ≤ s.size z ∧ s.size z ≤ 4 * s.size P := by
  have hp := h.pos
  have hz : 0 < z := by linarith
  have he : s.size z = s.size P * (P/z)^s.a := by
    rw [size,size,div_rpow hp.le hz.le,rpow_neg hp.le,rpow_neg hz.le]
    have : 0 < P ^ s.a := by positivity
    field_simp
  have hs : 1/32 ≤ (P/z)^s.a := calc
    (1:ℝ)/32 = (1/32:ℝ)^ (1:ℝ) := (rpow_one _).symm
    _ ≤ (1/32:ℝ)^s.a := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h.al
    _ ≤ _ := rpow_le_rpow (by norm_num) ((le_div_iff₀ hz).mpr (by linarith)) h.ap.le
  have ht : (P/z)^s.a ≤ 4 := calc
    _ ≤ (4:ℝ)^s.a := rpow_le_rpow (by positivity)
      ((div_le_iff₀ hz).mpr (by linarith)) h.ap.le
    _ ≤ (4:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) h.al
    _ = _ := rpow_one _
  rw [he]
  constructor <;> nlinarith [h.size_pos]

theorem shifted (hl : P/4 ≤ x*y) : 0 < x*y+s.v := by linarith [h.pos,h.vn]

theorem ratios (hl : P/4 ≤ x*y) :
    (1/2 ≤ s.ratio x y ∧ s.ratio x y ≤ 1) ∧
    ∀ k : ℝ, 0 ≤ k → k ≤ 2 → s.a/4 ≤ s.gap x y k ∧ s.gap x y k ≤ s.a := by
  have hz := h.shifted hl
  have hv := h.vn
  have ha := h.ap
  have hm : 4 ≤ s.a*(x*y) := by nlinarith [h.large]
  have hu : s.v ≤ x*y := by nlinarith [h.al,h.vl,h.pos]
  constructor
  · rw [ratio,le_div_iff₀ hz,div_le_iff₀ hz]
    constructor <;> linarith
  · intro k hk hk'
    rw [gap,le_div_iff₀ hz,div_le_iff₀ hz]
    constructor <;> nlinarith [h.al,h.vl]

theorem product_bounds (hl : P/4 ≤ x*y) (hu : x*y ≤ 16*P) :
    (s.size P / 64 ≤ -s.dx x y * x ∧ -s.dx x y * x ≤ 4 * s.size P) ∧
    s.size P / 128 ≤ s.dxx x y * x^2 ∧
    (0 ≤ s.dyx x y * x * y ∧ s.dyx x y * x * y ≤ 4 * s.a * s.size P) ∧
    s.a * s.size P / 512 ≤ -s.dyxx x y * x^2 * y := by
  obtain ⟨ha,hb,hc,hd⟩ := s.scaled (h.shifted hl)
  rw [ha,hb,hc,hd]
  obtain ⟨⟨hr,hr'⟩,hg⟩ := h.ratios hl
  obtain ⟨hg₁,hg₁'⟩ := hg 1 zero_le_one (by norm_num)
  obtain ⟨hg₂,hg₂'⟩ := hg 2 (by norm_num) le_rfl
  have hp := h.pos
  have hap := h.ap
  have hF := h.size_pos
  have h₀ := h.vn
  obtain ⟨hs,hs'⟩ := h.size_compare (z := x*y+s.v) (by linarith)
    (by nlinarith [h.large,h.al,h.vl])
  have hf : 0 ≤ s.size (x*y+s.v) := by linarith
  have hr₀ : 0 ≤ s.ratio x y := by linarith
  have ht : 1/4 ≤ (s.ratio x y)^2 := by nlinarith
  have hd' : s.size P/128 ≤ (1+s.a)*s.size (x*y+s.v)*(s.ratio x y)^2 := calc
    _ = 1*(s.size P/32)*(1/4) := by ring
    _ ≤ _ := by gcongr; linarith
  have hm : s.size (x*y+s.v)*s.ratio x y ≤ 4*s.size P := by
    nlinarith
  refine ⟨⟨by nlinarith,hm⟩,hd',⟨mul_nonneg (mul_nonneg hf hr₀) (by linarith),?_⟩,?_⟩
  · rw [mul_right_comm 4]
    exact mul_le_mul hm hg₁' (by linarith) (by positivity)
  · rw [show s.a * s.size P / 512 = s.size P / 128 * (s.a/4) by ring]
    exact mul_le_mul hd' hg₂ (by positivity) (by positivity)

end Valid
end MillsMeasure.Phase
