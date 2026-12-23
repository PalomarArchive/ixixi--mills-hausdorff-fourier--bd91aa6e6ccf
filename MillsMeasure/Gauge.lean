module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! The gauge is used only for small diameters. All logarithms are natural. -/
@[expose] public section
noncomputable section
open Real Filter Set
open scoped Topology
namespace MillsMeasure

/-- The correction factor, evaluated at a positive logarithmic length. -/
def R (L : ℝ) : ℝ := √L * exp ((log L)^2 / (2 * log 3))

/-- The formula near zero. Its values beyond exp(-1) are immaterial. -/
def gauge (r : ℝ) : ℝ := r * R (log r⁻¹)

theorem R_pos {L : ℝ} (h : 0 < L) : 0 < R L :=
  mul_pos (sqrt_pos.2 h) (exp_pos _)

@[simp] theorem gauge_zero : gauge 0 = 0 := by simp [gauge]

theorem gauge_pos {r : ℝ} (hr : 0 < r) (h : r < 1) : 0 < gauge r :=
  mul_pos hr (R_pos (log_pos (one_lt_inv₀ hr |>.mpr h)))

theorem log_R {L : ℝ} (h : 0 < L) :
    log (R L) = log L / 2 + (log L)^2 / (2 * log 3) := by
  rw [R, log_mul (sqrt_pos.2 h).ne' (exp_pos _).ne', log_sqrt h.le, log_exp]

theorem gauge_triple {L : ℝ} (h : 0 < L) : R (3 * L) = 3 * L * R L := by
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  have hL : 0 < 3 * L := by positivity
  apply log_injOn_pos (R_pos hL) (mul_pos hL (R_pos h))
  rw [log_mul hL.ne' (R_pos h).ne', log_R hL, log_R h, log_mul (by norm_num) h.ne']
  field_simp
  ring

/-- The exact product in the change from level 0 to level n. -/
theorem R_iterate {L : ℝ} (h : 0 < L) (n : ℕ) :
    R (3 ^ n * L) = (∏ i ∈ Finset.range n, (3 : ℝ) ^ (i + 1) * L) * R L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (3 : ℝ) ^ (n + 1) * L = 3 * (3 ^ n * L) by ring,
      gauge_triple (by positivity), ih, Finset.prod_range_succ]
    ring

private def logCost (L : ℝ) := log L / 2 + (log L)^2 / (2 * log 3) - L

private theorem gauge_eq_exp {r : ℝ} (hr : 0 < r) (h : r < 1) :
    gauge r = exp (logCost (log r⁻¹)) := by
  have hL := log_pos (one_lt_inv₀ hr |>.mpr h)
  rw [logCost, ← log_R hL, exp_sub, exp_log (R_pos hL), exp_log (inv_pos.mpr hr),
    div_inv_eq_mul, mul_comm, gauge]

private theorem logCost_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt logCost ((1 / 2 + log x / log 3) / x - 1) x := by
  have hd := hasDerivAt_log hx.ne'
  unfold logCost
  convert ((hd.div_const 2).add ((hd.pow 2).div_const (2 * log 3))).sub
    (hasDerivAt_id' x) using 1
  ring

private theorem logCost_anti : AntitoneOn logCost (Ici 1) := by
  have hpos : ∀ {x : ℝ}, x ∈ Ici (1 : ℝ) → 0 < x := fun {_} h => lt_of_lt_of_le one_pos h
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (1 / 2 + log x / log 3) / x - 1)
    (convex_Ici 1) (fun x hx => (logCost_deriv (hpos hx)).continuousAt.continuousWithinAt)
    (fun x hx => (logCost_deriv (hpos (interior_subset hx))).hasDerivWithinAt)
  intro x hx
  have hx1 : 1 ≤ x := interior_subset hx
  have hx0 := hpos hx1
  have h₃ : 1 < log 3 := (lt_log_iff_exp_lt (by norm_num)).2 exp_one_lt_three
  have hb : log x / log 3 ≤ log x := div_le_self (log_nonneg hx1) h₃.le
  exact sub_nonpos.mpr ((div_le_iff₀ hx0).2 (by linarith [log_le_sub_one_of_pos hx0]))

theorem gauge_mono : MonotoneOn gauge (Icc 0 (exp (-1))) := by
  intro x hx y hy hxy
  have hy1 : y < 1 := hy.2.trans_lt (exp_lt_one_iff.mpr (by norm_num))
  rcases hx.1.eq_or_lt with h | hx0
  · rw [← h, gauge_zero]
    rcases hy.1.eq_or_lt with e | hy0
    · rw [← e, gauge_zero]
    exact (gauge_pos hy0 hy1).le
  have hy0 := hx0.trans_le hxy
  have hL : 1 ≤ log y⁻¹ := by
    rw [log_inv]
    linarith [(log_le_iff_le_exp hy0).mpr hy.2]
  have hxy' := log_le_log (inv_pos.mpr hy0) (inv_anti₀ hx0 hxy)
  rw [gauge_eq_exp hx0 (hxy.trans_lt hy1), gauge_eq_exp hy0 hy1]
  exact exp_le_exp.mpr (logCost_anti hL (hL.trans hxy') hxy')

private theorem logCost_tendsto : Tendsto logCost atTop atBot := by
  have h₁ : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h := (h₁.div_const 2).add (h₂.div_const (2 * log 3))
  have h' := h.eventually (gt_mem_nhds (a := (1:ℝ)/2) (by norm_num))
  refine tendsto_atBot_mono' atTop ?_ (tendsto_id.const_mul_atTop_of_neg
    (show (-1 : ℝ)/2 < 0 by norm_num))
  filter_upwards [h', eventually_gt_atTop 0] with x hx hx0
  change log x / x / 2 + log x ^ 2 / x / (2 * log 3) < 1 / 2 at hx
  have hmul := mul_lt_mul_of_pos_right hx hx0
  rw [add_mul, div_right_comm (log x), div_right_comm (log x ^ 2),
    div_mul_cancel₀ _ hx0.ne', div_mul_cancel₀ _ hx0.ne'] at hmul
  unfold logCost
  change _ ≤ -1 / 2 * x
  linarith

theorem gauge_tendsto_zero : Tendsto gauge (𝓝[>] 0) (𝓝 0) := by
  have hL := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine (tendsto_exp_atBot.comp (logCost_tendsto.comp hL)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr h
  exact (gauge_eq_exp hr h).symm

end MillsMeasure
