module

public import MillsMeasure.Discrepancy

/-! The low frequency estimate via the discrete primitive of Λ - 1. -/
@[expose] public noncomputable section
open Finset Real
open scoped ArithmeticFunction
namespace MillsMeasure

theorem wave_lipschitz (x y : ℝ) : ‖wave x - wave y‖ ≤ 8*|x-y| := by
  have he : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [he,norm_mul,norm_wave,mul_one,wave,mul_comm _ Complex.I]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

namespace Phase

structure Positive (s : Phase) : Prop where
  ap : 0 < s.a
  small : s.a ≤ 1
  freq : 0 ≤ s.ξ
  vn : 0 ≤ s.v
  vl : s.v ≤ 1

variable {s : Phase} {P : ℕ} {Z L : ℝ} {w : ℕ → ℂ}

theorem Positive.dx_bound (h : s.Positive) {x p : ℝ} (hp : 0 < p) (hx : p ≤ x) :
    |s.dx x 1| ≤ s.size p / p := by
  have ha := h.ap
  have hf := h.freq
  have hv := h.vn
  have ht : 0 < x+s.v := by linarith
  rw [dx,mul_one,mul_one,neg_mul,neg_mul,abs_neg,abs_of_nonneg (by positivity),
    Real.rpow_sub_one ht.ne',← mul_div_assoc,size]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hp (by linarith) (by linarith))
      (by positivity)) hp (by linarith)

theorem Positive.variation (h : s.Positive) (hp : 0 < P) :
    jumps (fun i => wave (s.value i 1)) (Ico P (2*P)) ≤ 8*s.size P := by
  have hp₀ : 0 < (P:ℝ) := by positivity
  have ht (i) (hi : i ∈ Ico P (2*P)) :
      ‖wave (s.value (↑(i+1:ℕ)) 1) - wave (s.value i 1)‖ ≤ 8*(s.size P / P) := by
    have hx : (P:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
    have he (x) (h₁ : x ∈ Set.Icc (i:ℝ) ((i:ℝ)+1)) : 0 < x*1 + s.v :=
      by linarith [h₁.1,h.vn]
    obtain ⟨x,hx',he'⟩ := real_increment (le_add_of_nonneg_right zero_le_one)
      (fun x h₁ => s.deriv_value (he x h₁))
    refine (wave_lipschitz _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [Nat.cast_add_one,he',add_sub_cancel_left,mul_one]
    exact h.dx_bound hp₀ (hx.trans hx'.1)
  refine (sum_le_sum ht).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*P-P=P by omega]
  field_simp

def centered (s : Phase) (P : ℕ) (w : ℕ → ℂ) :=
  ∑ i ∈ Ico P (2*P), s.kernel w i * ((Λ i:ℂ)-1)

theorem low (hs : SchoenfeldInput) (hp : 75 ≤ P) (h : s.Positive)
    (hw : Window w P Z L) :
    ‖s.centered P w‖ ≤
      (L*Z^60+8*s.size P)*(2 * √(2*P) * (log (2*P))^2) := by
  have h₁ : ‖s.kernel w (2*P)‖ ≤ 1 := by
    rw [kernel,norm_mul,norm_wave,mul_one]
    exact hw.norm _
  have h₂ : jumps (s.kernel w) (Ico P (2*P)) ≤
      8*s.size P + jumps w (Ico 0 (2*P)) := by
    have ht := jumps_product (w := w) (W := 1) (z := fun i => wave (s.value i 1))
      (l := P) (u := 2*P) (Z := 1) (fun i _ => hw.norm i) (fun _ _ => (norm_wave _).le)
    rw [one_mul,mul_one] at ht
    exact ht.trans (add_le_add (h.variation (by omega))
      (jumps_mono w (Ico_subset_Ico_left (Nat.zero_le P))))
  exact (abel_bound (s.kernel w) (by positivity) (fun _ hl hu =>
    psi_discrepancy hs hp hl hu)).trans (mul_le_mul_of_nonneg_right
      (by linarith [hw.cost (2*P)]) (by positivity))

theorem Middle.unweighted (h : s.Middle Z) (hp : (P:ℝ) = Z^180)
    (hw : Window w P Z L) :
    ‖∑ i ∈ Ico P (2*P), s.kernel w i‖ ≤ 200000*L*Z^175 := by
  have hz := h.zpos
  have hp₀ : 0 < (P:ℝ) := hp.symm ▸ pow_pos hz _
  have hm : Z^108 ≤ (P:ℝ) := (pow_le_pow_right₀ h.zone (by decide : 108 ≤ 180)).trans_eq hp.symm
  have ht := h.typeI (l := P) (u := 2*P) hm zero_lt_one ((mul_one _).trans hp)
    (by linarith) (by push_cast; linarith) hw.norm hw.one
    ((add_le_add_right (jumps_mono w (Ico_subset_Ico_left (Nat.zero_le P))) _).trans
      (hw.cost (2*P)))
  refine ht.trans_eq ?_
  rw [hp]
  field_simp

end Phase
end MillsMeasure
