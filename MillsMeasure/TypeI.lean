module

public import MillsMeasure.ScaledPhase

/-! The short factor d is fixed. The interval may be truncated at either end
and the total jump cost is kept additive across derivative bands. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure.Phase.Valid

variable {s : Phase} {P d M : ℝ} (h : s.Valid P)
include h

theorem fixed_bounds (hm : 0 < M) (hd : 0 < d) (hp : M*d = P)
    {x : ℝ} (hl : M/2 ≤ x) (hu : x ≤ 4*M) :
    0 < x*d+s.v ∧ (s.size P/(256*M) ≤ -s.dx x d ∧ -s.dx x d ≤ 8*s.size P/M) ∧
    s.size P/(2048*M^2) ≤ s.dxx x d := by
  have hx : 0 < x := by linarith
  have hf := h.size_pos
  have hl' : P/4 ≤ x*d := by nlinarith [h.pos]
  have hu' : x*d ≤ 16*P := by nlinarith [h.pos]
  obtain ⟨⟨ha,hb⟩,hc,_⟩ := h.product_bounds hl' hu'
  have ht : 0 ≤ -s.dx x d := nonneg_of_mul_nonneg_left (le_trans (by positivity) ha) hx
  have ht' : 0 ≤ s.dxx x d := nonneg_of_mul_nonneg_left (le_trans (by positivity) hc)
    (by positivity)
  refine ⟨h.shifted hl',⟨?_,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [le_div_iff₀ hm]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have hx' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hu 2) ht'
    linarith

theorem fixed_test (hm : 0 < M) (hd : 0 < d) (hp : M*d = P)
    {l u : ℕ} (hl : M/2 ≤ l) (hu : (u:ℝ) ≤ 4*M) :
    Rising (fun i => s.value i d) l u (s.size P / (2048*M^2)) ∧
    ∀ i ∈ Ico l u, s.size P / (256*M) ≤ - diff (fun i => s.value i d) i ∧
                    - diff (fun i => s.value i d) i ≤ 8 * s.size P / M := by
  have hz (x : ℝ) (hx : x ∈ Set.Icc (l:ℝ) u) :=
    h.fixed_bounds hm hd hp (hl.trans hx.1) (hx.2.trans hu)
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc (l:ℝ) u) :=
    s.deriv_value (hz x hx).1
  refine ⟨rising_of_deriv h₁ (fun x hx => s.deriv_dx (hz x hx).1)
    (fun x hx => (hz x hx).2.2),fun i hi => ?_⟩
  obtain ⟨x,hx,he⟩ := diff_eq_deriv h₁ hi
  rw [he]
  exact (hz x hx).2.1

variable {l u : ℕ} {w : ℕ → ℂ}

theorem small_derivative (hm : 0 < M) (hd : 0 < d) (hp : M*d = P)
    (hl : M/2 ≤ l) (hu : (u:ℝ) ≤ 4*M) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hs : 16*s.size P ≤ M) :
    ‖∑ i ∈ Ico l u, w i * wave (s.value i d)‖ ≤
      (1+jumps w (Ico l u)) * (1024*M / s.size P) := by
  have hf := h.size_pos
  obtain ⟨hr,hb⟩ := h.fixed_test hm hd hp hl hu
  rw [show 1024*M / s.size P = 4/(s.size P/(256*M)) by field_simp;ring]
  apply weighted_band hw hr (by positivity) (by positivity) (-1)
  intro i hi
  obtain ⟨ha,hb'⟩ := hb i hi
  have ht : 8*s.size P / M ≤ 1/2 := (div_le_iff₀ hm).mpr (by linarith)
  push_cast
  constructor <;> linarith

theorem large_derivative (hm : 0 < M) (hd : 0 < d) (hp : M*d = P)
    (hl : M/2 ≤ l) (hu : (u:ℝ) ≤ 4*M) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hs : M ≤ 16*s.size P) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ‖∑ i ∈ Ico l u, w i * wave (s.value i d)‖ ≤
      jumps w (Ico l u) * (4/η) + 288*s.size P/(M*η) + 196608*(M*η) := by
  have hf := h.size_pos
  obtain ⟨hr,hb⟩ := h.fixed_test hm hd hp hl hu
  have h₁ (i) (hi : i ∈ Ico l u) : |diff (fun i => s.value i d) i| ≤ 8*s.size P/M := by
    have ht := hb i hi
    rw [abs_of_nonpos (by linarith [show 0 < s.size P/(256*M) by positivity])]
    exact ht.2
  refine (weighted_curvature_sum hw hr (by positivity) hη (by positivity) h₁).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hh : 2 * (8*s.size P/M) + 2 ≤ 48*s.size P/M := by
    field_simp
    linarith
  have hk : 4/η + 2*(η/(s.size P/(2048*M^2))+1) ≤
      6/η + 2*(η/(s.size P/(2048*M^2))) := by
    have hh' : 1 ≤ 1/η := (le_div_iff₀ hη).mpr (by linarith)
    rw [show (4:ℝ)/η = 4*(1/η) by ring,show (6:ℝ)/η = 6*(1/η) by ring]
    linarith
  refine (mul_le_mul hh hk (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end MillsMeasure.Phase.Valid
