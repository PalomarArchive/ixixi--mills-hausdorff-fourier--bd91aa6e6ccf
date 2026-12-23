module

public import MillsMeasure.Rounding

/-! The gain on one rectangle, including all rounding and padding. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

theorem row_saving {a Z W M : ℝ} {H : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 0 < Z) (hw : 0 < W) (hm : 0 < M)
    (hh : Z^10 ≤ H) (hl : a*Z^10/2 ≤ √(W*H)) (hu : √(W*H) ≤ M/Z^10) :
    M + 2 * rowCost H (8192 * √W) (2048 * M / √W) ≤ 32769 * H * M / (a*Z^10) := by
  have hh' : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hh
  have hw' : 0 < √W := by positivity
  have he : rowCost H (8192 * √W) (2048 * M / √W) =
      8192*H*√(W*H) + 4096*M*H/√(W*H) := by
    rw [rowCost,sqrt_mul hw.le]
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x * M) (sq_sqrt hh'.le)]
  rw [he]
  have h₁ : 8192*H*√(W*H) ≤ 8192*H*M/(a*Z^10) := by
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    field_simp
    exact ha'
  have h₂ : 4096*M*H/√(W*H) ≤ 8192*H*M/(a*Z^10) := by
    field_simp
    rw [mul_comm W] at hl
    linarith
  have h₃ : M ≤ (H:ℝ)*M/(a*Z^10) := by
    field_simp
    nlinarith
  rw [show 32769 * (H:ℝ)*M/(a*Z^10) =
    H*M/(a*Z^10) + 2*(8192*H*M/(a*Z^10)+8192*H*M/(a*Z^10)) by ring]
  exact add_le_add h₃ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num))

theorem block_saving {a Z W : ℝ} {m H : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1) (hz : 0 < Z) (hw : 0 < W) (hm : 0 < (m:ℝ))
    (hh : Z^10 ≤ H) (hl : a*Z^10/2 ≤ √(W*H)) (hu : √(W*H) ≤ m/Z^10) :
    blockCost (Ico m (2*m)) H (8192 * √W) (2048 * m / √W) ≤
      256*H*m/(a*Z^5) := by
  rw [blockCost,Nat.card_Ico,show 2*m-m=m by omega,← sqrt_mul hm.le]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (row_saving ha ha' hz hw hm hh hl hu) (by positivity)) hm.le).trans ?_
  have hh' := lt_of_lt_of_le (by positivity : 0 < Z^10) hh
  field_simp
  linarith

theorem bilinear_pad {D : Finset ℕ} {N U T : ℕ} {b : ℕ → ℂ}
    (a w : ℕ → ℂ) (f : ℕ → ℕ → ℝ) (hu : U ≤ T) (hb : ∀ i, U ≤ i → b i = 0) :
    bilinear D N U a b w f = bilinear D N T a b w f := by
  refine sum_congr rfl (fun d _ => sum_subset (Ico_subset_Ico_right hu) fun i hi hi' => ?_)
  have h : U ≤ i := by simp only [mem_Ico] at hi hi'; omega
  simp [term,hb i h]

namespace Phase.Middle

variable {s : Phase} {Z L : ℝ} {m N : ℕ} (h : s.Middle Z)
include h

theorem typeII (r : s.Box (Z^180) m N) (hl : Z^36 ≤ 2*m) (hu : (m:ℝ) ≤ 2*Z^90)
    {a b w : ℕ → ℂ} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (ht : ∀ i, 2*N ≤ i → b i = 0) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hL : 0 ≤ L) (hv : jumps w (Ico 0 (6*m*N)) ≤ L*Z^60) :
    ‖bilinear (Ico m (2*m)) N (2*N) a b w s.grid‖ ≤
      (512/s.a + L) * m * N / Z^5 := by
  obtain ⟨H,hH,hH',hlo,hhi⟩ := h.length r hl hu
  have hz := h.zpos
  have h₀ := h.ap
  have h₁ := h.zone
  have hm := r.mp
  have hn := r.np
  have hh₀ : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  have hh : 0 < H := by exact_mod_cast hh₀
  have hn' : H ≤ N := by
    exact_mod_cast (show (H:ℝ) ≤ N from
      (le_mul_of_one_le_right hh₀.le (one_le_pow₀ h₁ (n := 65))).trans hH')
  let B := N/H + 1
  have hb₀ : 2*N ≤ N+B*H := by
    have := Nat.lt_mul_div_succ N hh
    unfold B
    rw [Nat.mul_comm _ H]
    omega
  have hb₁ : B*H ≤ 2*N := by
    unfold B
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self N H
    omega
  rw [bilinear_pad (T := N+B*H) a w s.grid hb₀ ht]
  refine (r.typeII ha hb hw hv hb₁).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (block_saving h.ap h.al hz r.rate_pos hm hH hlo hhi) (Nat.cast_nonneg B)) le_rfl).trans ?_
  have hb₂ : (B:ℝ)*H ≤ 2*N := by exact_mod_cast hb₁
  have h₂ : (B:ℝ)*(256*H*m/(s.a*Z^5)) ≤ 512/s.a*m*N/Z^5 := by
    field_simp
    linarith
  have h₃ : (H:ℝ)*(m*(L*Z^60)) ≤ L*m*N/Z^5 := by
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left hH' (mul_nonneg hL hm.le) using 1
    ring
  exact (add_le_add h₂ h₃).trans_eq (by ring)

end Phase.Middle
end MillsMeasure
