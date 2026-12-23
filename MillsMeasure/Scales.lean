module

public import MillsMeasure.Clipping

/-! The three scales of the interval estimate. In logarithmic coordinates,
the transition out of the child scale is at L / (log L)^2. -/
@[expose] public noncomputable section
open Real Filter
open scoped Topology
namespace MillsMeasure

def cutoff (L : ℝ) : ℝ := L / (log L)^2

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  have ht : Tendsto (fun L : ℝ => log L ^ 2 / L) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2
      (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht, show ∀ᶠ L : ℝ in atTop, 0 < log L ^ 2 / L by
    filter_upwards [eventually_gt_atTop 1] with L hL
    have := log_pos hL
    positivity⟩
  unfold cutoff
  simpa [Function.comp_def] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp ht'

theorem near_R {L T ε : ℝ} (hl : 1 < L) (hu1 : 1 ≤ log L) (he : 10 ≤ ε * log L)
    (ht : L ≤ T) (hs : 3*L - cutoff L ≤ T) :
    R (3*L) ≤ exp ε * R T := by
  have hl0 := one_pos.trans hl
  have hu := log_pos hl
  have ht0 := hl0.trans_le ht
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ε * log L) hu
  have hR := R_pos ht0
  rcases le_total (3*L) T with h | h
  · exact (R_mono (by linarith) h).trans (le_mul_of_one_le_left hR.le (one_le_exp_iff.mpr hε))
  have hx : 0 ≤ log (3*L) - log T := sub_nonneg.mpr (log_le_log ht0 h)
  have hx' : log (3*L) - log T ≤ 1 / (log L)^2 := by
    rw [← log_div (by positivity) ht0.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ ht0]
    have hle := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1 / log L ^ 2)
    rw [add_mul, one_mul]
    rw [div_mul_eq_mul_div,one_mul] at hle
    unfold cutoff at hs
    linarith
  have h₃ := (lt_log_iff_exp_lt (show (0:ℝ) < 3 by norm_num)).mpr exp_one_lt_three
  have hu' : log (3*L) ≤ 3 + log L := by
    rw [log_mul (by norm_num) hl0.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have hlow : 0 ≤ log T := log_nonneg (by linarith)
  have hd : (log (3*L)^2 - log T ^ 2) / (2 * log 3) ≤
      (log (3*L)^2 - log T ^ 2) / 2 :=
    div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by linarith)
  rw [sub_div] at hd
  apply (log_le_log_iff (R_pos (by positivity)) (mul_pos (exp_pos _) hR)).mp
  rw [log_mul (exp_pos _).ne' hR.ne', log_exp, log_R (by positivity), log_R ht0]
  have hbound : (log (3*L) - log T) * (4 + log L) ≤ ε := by
    refine (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ 4 + log L)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right he hu.le]
  nlinarith [mul_nonneg hx (show 0 ≤ 7 + 2*log L - log (3*L) - log T by linarith)]

theorem mid_R_eventually : ∀ᶠ L : ℝ in atTop, ∀ T : ℝ, (11/10)*L ≤ T →
    18 * R (3*L) ≤ cutoff L * R T := by
  let β : ℝ := log (11/10) / log 3
  have h₃ := log_pos (show (1:ℝ) < 3 by norm_num)
  have hx := log_pos (show (1:ℝ) < 11/10 by norm_num)
  have hβ : 0 < β := div_pos hx h₃
  have ht : Tendsto (fun L : ℝ => log L ^ 2 / L ^ β) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 hβ).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop 1, ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/54 by norm_num))] with L hL he T hT
  have hl0 := one_pos.trans hL
  have hu := log_pos hL
  have hR := R_pos hl0
  have hf : 54 * log L ^ 2 ≤ L ^ β := by
    linarith [(div_lt_iff₀ (rpow_pos_of_pos hl0 β)).mp he]
  have hratio : L ^ β * R L ≤ R ((11/10)*L) := by
    apply (log_le_log_iff (by positivity) (R_pos (by positivity))).mp
    rw [log_mul (by positivity) hR.ne', log_rpow hl0, log_R hl0, log_R (by positivity),
      log_mul (by norm_num) hl0.ne']
    unfold β
    field_simp
    nlinarith [mul_pos hx h₃]
  have hg : 54 * log L ^ 2 * R L ≤ R T :=
    (mul_le_mul_of_nonneg_right hf hR.le).trans (hratio.trans (R_mono (by linarith) hT))
  rw [gauge_triple hl0, cutoff]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ L / log L ^ 2))
  exact le_of_eq (by field_simp; ring)

theorem scale_relation {m p r : ℝ} (hm : 1 ≤ m) (hp : 1 < p) (hr : 0 < r) :
    3 * log p - log r⁻¹ ≤ log (r / step m p) := by
  have hp0 := one_pos.trans hp
  have hd := step_pos (one_pos.trans_le hm) hp0
  have hs : step m p ≤ 1 / p^3 :=
    (step_small hm hp).trans (one_div_le_one_div_of_le (by positivity) (by linarith [pow_pos hp0 3]))
  have ht := log_le_log hd hs
  rw [one_div, log_inv, log_pow, Nat.cast_ofNat] at ht
  rw [log_div hr.ne' hd.ne', log_inv]
  linarith

end MillsMeasure
