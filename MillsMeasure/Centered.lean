module

public import MillsMeasure.Low

/-! Low and middle frequencies on the same dyadic grid. -/
@[expose] public noncomputable section
open Filter Finset Real
open scoped ArithmeticFunction
namespace MillsMeasure.Phase

def shiftedSum (s : Phase) (P : ℕ) (w : ℕ → ℂ) :=
  ∑ i ∈ Ico P (2*P), s.kernel w i * ((primeLog s.v i : ℂ)-1)

variable {s : Phase} {P : ℕ} {w : ℕ → ℂ}

theorem shift_error (h : s.Positive) (hp : 0 < P) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖s.shiftedSum P w - s.centered P w‖ ≤ 1 + 2 * √(2*P) * log (2*P) := by
  rw [shiftedSum,centered,← sum_sub_distrib]
  refine (norm_sum_le_of_le _ ?_).trans (shift_total hp h.vn h.vl)
  intro i _
  rw [← mul_sub,sub_sub_sub_cancel_right,← Complex.ofReal_sub,norm_mul,Complex.norm_real,
    norm_eq_abs,kernel,norm_mul,norm_wave,mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw i)

theorem low_power (hs : SchoenfeldInput) (hp : 75 ≤ P) (h : s.Positive)
    (hw : Window w P ((P:ℝ)^(1/180:ℝ)) 7)
    (hf : s.size P ≤ (P:ℝ)^(1/2-δ))
    {ε : ℝ} (hl : (log (2*P))^2 ≤ (P:ℝ)^ε) :
    ‖s.centered P w‖ ≤ 60 * (P:ℝ)^(1-δ+ε) := by
  have h₀ : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have ht : ((P:ℝ)^(1/180:ℝ))^60 ≤ (P:ℝ)^(1/2-δ) := by
    rw [root_power (by positivity)]
    exact rpow_le_rpow_of_exponent_le h₀ (by norm_num [δ])
  have hr : √(2*P) ≤ 2 * (P:ℝ)^((1:ℝ)/2) := by
    rw [← sqrt_eq_rpow,sqrt_mul (by norm_num)]
    gcongr
    exact (sqrt_le_iff.mpr (by norm_num))
  have hn := h.freq
  have ha := h.ap
  refine (low hs hp h hw).trans ?_
  refine (mul_le_mul (show 7*((P:ℝ)^(1/180:ℝ))^60+8*s.size P ≤ 15*(P:ℝ)^(1/2-δ)
    by linarith) (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
      hl (sq_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [show (1:ℝ)-δ+ε = (1/2-δ)+1/2+ε by ring,
    rpow_add (by positivity),rpow_add (by positivity)]
  ring

theorem centered_limit (hs : SchoenfeldInput) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ k : ℕ, 2*P = 2^k → ∀ s : Phase, s.Positive →
      1/s.a ≤ C*log (2*P) → s.size P ≤ (P:ℝ)^(1+δ) →
      ∀ w : ℕ → ℂ, Window w P ((P:ℝ)^(1/180:ℝ)) 7 →
        ‖s.centered P w‖ ≤ 1500000*(P:ℝ)^(1-δ+ε) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_log_power 1 (show 0 < ε/2 by positivity))
  filter_upwards [ht,eventually_ge_atTop 75,dyadic_mangoldt hε C,eventually_middle C] with
    P ht hp hd hm k hk s h hc hf w hw
  have h₀ : 1 ≤ (P:ℝ) := by exact_mod_cast (show 1 ≤ P by omega)
  have hp' := one_pos.trans_le h₀
  have hpow : 0 < (P:ℝ)^(1-δ+ε) := by positivity
  rcases le_or_gt (s.size P) ((P:ℝ)^(1/2-δ)) with hl | hl
  · change 1*log (2*P) ≤ (P:ℝ)^(ε/2) at ht
    rw [one_mul] at ht
    have he := pow_le_pow_left₀ (log_nonneg (by linarith)) ht 2
    rw [← rpow_mul_natCast hp'.le,show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring] at he
    exact (low_power hs hp h hw hl he).trans (by linarith)
  · have hξ : 0 < s.ξ := lt_of_le_of_ne h.freq fun he => by
      simp only [size,← he,mul_zero,zero_mul] at hl
      exact (by positivity : 0 < (P:ℝ)^(1/2-δ)).not_gt hl
    have h₁ := hd k hk s h.ap h.small hξ h.vn h.vl hc hl.le hf w 7 hw
    have h₂ := hm s h.ap h.small hξ h.vn h.vl hc hl.le hf
    have hP : (P:ℝ) = ((P:ℝ)^(1/180:ℝ))^180 := by rw [root_power hp'.le]; norm_num
    have hu := h₂.unweighted hP hw
    rw [root_power hp'.le] at hu
    have he : s.centered P w = primeWave s P w - ∑ i ∈ Ico P (2*P), s.kernel w i := by
      rw [centered,primeWave,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    have hb := rpow_le_rpow_of_exponent_le h₀ (show (↑(175:ℕ):ℝ)/180 ≤ 1-δ+ε by
      unfold δ; push_cast; linarith)
    linarith

theorem shifted_limit (hs : SchoenfeldInput) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ k : ℕ, 2*P = 2^k → ∀ s : Phase, s.Positive →
      1/s.a ≤ C*log (2*P) → s.size P ≤ (P:ℝ)^(1+δ) →
      ∀ w : ℕ → ℂ, Window w P ((P:ℝ)^(1/180:ℝ)) 7 →
        ‖s.shiftedSum P w‖ ≤ 2000000*(P:ℝ)^(1-δ+ε) := by
  filter_upwards [centered_limit hs hε C,eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_log_power 1 hε)] with P hc hp hl k hk s h hm hf w hw
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  change 1*log (2*P) ≤ (P:ℝ)^ε at hl
  rw [one_mul] at hl
  have hr : √(2*P) ≤ 2 * (P:ℝ)^((1:ℝ)/2) := by
    rw [← sqrt_eq_rpow,sqrt_mul (by norm_num)]
    gcongr
    exact sqrt_le_iff.mpr (by norm_num)
  have ht : 2*√(2*P)*log (2*P) ≤ 4*(P:ℝ)^(1-δ+ε) := calc
    _ ≤ 2*(2*(P:ℝ)^((1:ℝ)/2))*(P:ℝ)^ε := by
      have := log_nonneg (by linarith : (1:ℝ) ≤ 2*P)
      gcongr
    _ = 4*(P:ℝ)^(1/2+ε) := by rw [rpow_add (by positivity)]; ring
    _ ≤ _ := by gcongr; norm_num [δ]
  have he := shift_error h hp hw.norm
  have hb := hc k hk s h hm hf w hw
  have h₁ := one_le_rpow hp' (show 0 ≤ 1-δ+ε by unfold δ; linarith)
  exact (norm_le_norm_add_norm_sub (s.centered P w) (s.shiftedSum P w)).trans (by
    linarith [norm_sub_rev (s.shiftedSum P w) (s.centered P w)])

end MillsMeasure.Phase
