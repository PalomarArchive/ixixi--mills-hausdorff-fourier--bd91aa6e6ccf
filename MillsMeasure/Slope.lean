module

public import MillsMeasure.Parts

/-! Monotonicity down to the first possible prime label. -/
@[expose] public noncomputable section
open Real Set Filter
open scoped Topology
namespace MillsMeasure

def slopeR (t : ℝ) := R t * ((1/2 + log t/log 3)/t)

theorem slopeR_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt R (slopeR t) t := by
  have hd := hasDerivAt_log ht.ne'
  have he := ((hd.div_const 2).add ((hd.pow 2).div_const (2 * log 3))).exp
  have he' : R =ᶠ[𝓝 t] (fun x => exp (log x / 2 + (log x)^2/(2*log 3))) := by
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [← log_R hx,exp_log (R_pos hx)]
  convert he.congr_of_eventuallyEq he' using 1
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [slopeR,← log_R ht,exp_log (R_pos ht)]
  ring

theorem slopeR_nonneg {t : ℝ} (ht : log 2 ≤ t) : 0 ≤ slopeR t := by
  have h₂ := log_two_gt_d9
  have ht₀ : 0 < t := by linarith
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have h : 0 ≤ log (3*t^2) := log_nonneg (by nlinarith)
  rw [log_mul (by norm_num) (by positivity),log_pow] at h
  unfold slopeR
  refine mul_nonneg (R_pos ht₀).le (div_nonneg ?_ ht₀.le)
  field_simp
  push_cast at h
  linarith

theorem R_increasing : MonotoneOn R (Ici (log 2)) := by
  have ht (x) (hx : x ∈ Ici (log 2)) := slopeR_deriv ((log_pos (by norm_num)).trans_le hx)
  exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := slopeR) (convex_Ici _)
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => (ht x (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => slopeR_nonneg (interior_subset hx))

def slopeDensity (j : ℕ) (x : ℝ) :=
  slopeR ((exponent j:ℝ)*log x⁻¹) * (exponent j * (-(x⁻¹)))

theorem slopeDensity_deriv {j : ℕ} {x : ℝ} (hx : 0 < x)
    (ht : 0 < (exponent j:ℝ)*log x⁻¹) :
    HasDerivAt (stageDensity j) (slopeDensity j x) x := by
  have h : HasDerivAt (fun y : ℝ => (exponent j:ℝ) * log y⁻¹)
      (exponent j * (-(x⁻¹))) x := by
    simp_rw [log_inv]
    exact (hasDerivAt_log hx.ne').neg.const_mul _
  exact (slopeR_deriv ht).comp x h

theorem unit_parts {i j n : ℕ} (hi : 0 < i)
    (hl : log 2 ≤ (exponent j:ℝ) / exponent n * log i) (ξ : ℝ) :
    |ξ| * ‖unitIntegral j n i ξ‖ ≤
      2 * R ((exponent j:ℝ) / exponent n * log ((i:ℝ)+1)) := by
  have hm := one_pos.trans_le (exp_ge_one n)
  have hj := one_pos.trans_le (exp_ge_one j)
  have hp : 0 < (i:ℝ) := by positivity
  have hi' := add_pos hp one_pos
  let a := edge (exponent n) ((i:ℝ)+1)
  let b := edge (exponent n) i
  have hab : a ≤ b := (edge_anti hm hp hi' (lt_add_one _)).le
  have hx (x) (h : x ∈ Icc a b) := (edge_pos _ hi').trans_le h.1
  have ht (x) (h : x ∈ Icc a b) : log 2 ≤ (exponent j:ℝ)*log x⁻¹ := by
    have hb : (exponent j:ℝ) / exponent n * log i = exponent j * log b⁻¹ := by
      rw [show b = (i:ℝ)^(-(1/(exponent n:ℝ))) from rfl,log_inv,log_rpow hp]
      ring
    exact hl.trans (hb.le.trans (mul_le_mul_of_nonneg_left (log_le_log
      (inv_pos.mpr (edge_pos _ hp)) (inv_anti₀ (hx x h) h.2)) hj.le))
  have ht' (x) (h : x ∈ Icc a b) := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (ht x h)
  rw [unit_interval hi,← density_at_edge j n hi']
  refine decreasing_parts hab (f' := slopeDensity j)
    (fun x h => slopeDensity_deriv (hx x h) (ht' x h)) ?_ ?_ (fun x _ => density_nonneg j x) ξ
  · intro x h
    have := hx x h
    have := ht' x h
    unfold slopeDensity slopeR R
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  · intro x h
    exact mul_nonpos_of_nonneg_of_nonpos (slopeR_nonneg (ht x h))
      (mul_nonpos_of_nonneg_of_nonpos hj.le (neg_nonpos.mpr (inv_pos.mpr (hx x h)).le))

end MillsMeasure
