module

public import MillsMeasure.PathMass

/-! Uniform comparison between the geometric diameter cost and the branch
weight. The dependence on the first label is explicit. -/
@[expose] public noncomputable section
open Real Filter
open scoped Topology
namespace MillsMeasure

def rho (L : ℝ) : ℝ := (50 + log L)^2 / L

theorem rho_tendsto : Tendsto rho atTop (𝓝 0) := by
  have ha : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2
      (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hb : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc : Tendsto (fun x : ℝ => 2500 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hd := (ha.add (hb.const_mul 100)).add hc
  simp only [mul_zero,add_zero] at hd
  exact hd.congr (fun x => by unfold rho; ring)

theorem log_R_variation {L T B : ℝ} (hl : 1 ≤ L) (ht : L ≤ T)
    (hb : 0 ≤ B) (hb' : B ≤ L+1) (hu : T ≤ L + (25 + log L + B)) :
    log (R T) - log (R L) + 9 / L^2 ≤ rho L * (1+B) := by
  have hl0 := one_pos.trans_le hl
  have ht0 := hl0.trans_le ht
  have hlog := log_nonneg hl
  have hx := log_le_log hl0 ht
  have h₃ := (lt_log_iff_exp_lt (show (0:ℝ) < 3 by norm_num)).2 exp_one_lt_three
  have hv : log T - log L ≤ (25 + log L + B) / L := by
    rw [← log_div ht0.ne' hl0.ne']
    refine (log_le_sub_one_of_pos (div_pos ht0 hl0)).trans ?_
    field_simp
    linarith
  have hT : log T ≤ log L + 28 := by
    have : (25 + log L + B) / L ≤ 28 :=
      (div_le_iff₀ hl0).mpr (by linarith [log_le_sub_one_of_pos hl0])
    linarith
  have hd : log (R T) - log (R L) ≤ (log T - log L) * (25 + log L) := by
    rw [log_R ht0, log_R hl0]
    have h₁ : ((log T)^2 - (log L)^2) / (2 * log 3) ≤
        ((log T)^2 - (log L)^2) / 2 :=
      div_le_div_of_nonneg_left (by nlinarith) (by norm_num) (by linarith)
    rw [sub_div] at h₁
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ log L + 28 - log T by linarith)]
  have hh := hd.trans (mul_le_mul_of_nonneg_right hv (by positivity))
  have h9 : 9 / L^2 ≤ 9 / L :=
    div_le_div_of_nonneg_left (by norm_num) hl0 (by nlinarith)
  refine (add_le_add hh h9).trans ?_
  unfold rho
  field_simp
  nlinarith [mul_nonneg hb hlog, mul_nonneg hb (sq_nonneg (log L))]

theorem width_log_bounds {m p : ℝ} (hm : 1 ≤ m) (hp : 1 < p) :
    log p ≤ log (width m p)⁻¹ ∧
    log (width m p)⁻¹ ≤ log (p+1) + log m + log (p+1) / m := by
  have hm0 := one_pos.trans_le hm
  have hp0 := one_pos.trans hp
  have hp1 := add_pos hp0 one_pos
  have hw := width_pos hm0 hp0
  have hq := edge_pos m hp1
  obtain ⟨hl,hu⟩ := width_bounds hm0 hp0
  constructor
  · have he : edge m p ≤ 1 := rpow_le_one_of_one_le_of_nonpos hp.le
      (neg_nonpos.mpr (by positivity))
    apply log_le_log hp0
    rw [le_inv_comm₀ hp0 hw, ← one_div]
    exact hu.trans (div_le_div₀ zero_le_one he (by positivity) (le_mul_of_one_le_left hp0.le hm))
  · refine (log_le_log (inv_pos.mpr hw) (inv_anti₀ (by positivity) hl)).trans ?_
    rw [log_inv, log_div hq.ne' (by positivity), log_mul hm0.ne' hp1.ne', edge, log_rpow hp1]
    exact le_of_eq (by ring)

theorem cost_error {m B : ℝ} {a : ℕ} {p : ℝ} (he : p = a) (hm : 1 ≤ m) (hp : 1 < p) (hl : 1 ≤ log p)
    (hm' : m ≤ 20 * log p) (hb : log p / m ≤ B) (hb' : B ≤ log p+1) :
    gauge (width m p) ≤ exp (rho (log p) * (1+B)) * lower m a := by
  have hm0 := one_pos.trans_le hm
  have hp0 := one_pos.trans hp
  have hl0 := log_pos hp
  have hb0 := (div_pos hl0 hm0).le.trans hb
  have hlog : log (p+1) ≤ log p + 1 := by
    have h' := log_le_log (show 0 < p+1 by positivity) (show p+1 ≤ p*2 by linarith)
    rw [log_mul hp0.ne' (by norm_num)] at h'
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hlogm := log_le_log hm0 hm'
  rw [log_mul (by norm_num) hl0.ne'] at hlogm
  obtain ⟨ha,hu⟩ := width_log_bounds hm hp
  have ht := log_R_variation hl ha hb0 hb' (hu.trans (by
    have h := div_le_div_of_nonneg_right hlog hm0.le
    rw [add_div] at h
    linarith [one_div_le_one_div_of_le one_pos hm,
      log_le_sub_one_of_pos (show (0:ℝ) < 20 by norm_num)]))
  have hr := exp_le_exp.mpr (show log (R (log (width m p)⁻¹)) ≤
    rho (log p) * (1+B) + (-(9 * err p)) + log (R (log p)) by
      unfold err
      rw [← mul_div_assoc, mul_one]
      linarith)
  rw [exp_log (R_pos (hl0.trans_le ha)), exp_add, exp_log (R_pos hl0), exp_add] at hr
  rw [lower, ← he, gauge, weight]
  exact (mul_le_mul_of_nonneg_left hr (width_pos hm0 hp0).le).trans_eq (by ring)

end MillsMeasure
