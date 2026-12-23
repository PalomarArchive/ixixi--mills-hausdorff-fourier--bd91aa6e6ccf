module

public import MillsMeasure.CylinderMass
public import Mathlib.Analysis.PSeries

/-! Summable domination over first labels. In the tail the same power
majorizes every stage, including stage zero. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped ENNReal Topology
namespace MillsMeasure

theorem labels_finite (p : Root) (n : ℕ) : (labels (firstSection p) n).Finite := by
  refine (Set.finite_Iic ((p.val+1)^exponent n)).subset ?_
  intro q hq
  obtain ⟨A,ha,he,hq'⟩ := actual_label p ⟨q,hq⟩
  change p.val = label A 0 at he
  change q = label A n at hq'
  have ha' := one_pos.trans ha.1
  have hh : A ≤ (p.val:ℝ)+1 := by
    rw [he]
    exact (le_self_pow₀ ha.1.le (exponent_pos 0).ne').trans (Nat.lt_floor_add_one _).le
  rw [hq', mem_Iic]
  unfold label
  exact Nat.floor_le_of_le (by push_cast; gcongr)

theorem first_cost_lt_top (p : Root) (n : ℕ) : levelCost (firstSection p) n < ∞ := by
  let _ := (labels_finite p n).fintype
  rw [levelCost, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem total_bound {p : Root} {n : ℕ} {c : ℝ≥0∞}
    (hc : ∀ q : labels (firstSection p) n, cost (ediam (cell (firstSection p) n q)) ≤
      c * node 0 p.val (cell (firstSection p) n q)) :
    levelCost (firstSection p) n ≤ c * node 0 p.val univ := by
  refine (ENNReal.tsum_le_tsum hc).trans ?_
  rw [ENNReal.tsum_mul_left,
    ← measure_iUnion (cells_disjoint _ _) (fun _ => measurableSet_Ioc)]
  exact mul_le_mul_right (measure_mono (subset_univ _)) _

private theorem root_tail {p : ℕ} (hl : 10 ≤ log p) (hr : rho (log p) ≤ 1/1000)
    (hp : 1 < (p:ℝ)) :
    upper (exponent 0) p ≤ (p:ℝ)^(-(5/4):ℝ) := by
  have hp0 := one_pos.trans hp
  have hl0 := log_pos hp
  have hl' : 1 ≤ log p := by linarith
  have h₃ := (lt_log_iff_exp_lt (show (0:ℝ) < 3 by norm_num)).2 exp_one_lt_three
  have hr' := (div_le_iff₀ hl0).mp hr
  have hlog := log_nonneg hl'
  have hR : log (R (log p)) ≤ log p / 1000 := by
    rw [log_R hl0]
    have hv : log (log p)^2 / (2*log 3) ≤ log (log p)^2 / 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    nlinarith
  have he : 9 * err p ≤ 9/100 := by
    unfold err
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hfactor : exp (9 * err p) * R (log p) ≤ (p:ℝ)^(1/12:ℝ) := by
    rw [rpow_def_of_pos hp0, ← exp_log (R_pos hl0), ← exp_add, exp_le_exp]
    linarith
  have hwidth : width (exponent 0) p ≤ (p:ℝ)^(-(1/3):ℝ) / p := by
    norm_num [exponent]
    exact (width_bounds (by norm_num : (0:ℝ) < 3) hp0).2.trans
      (div_le_div_of_nonneg_left (edge_pos _ hp0).le hp0 (by linarith))
  unfold upper weight
  rw [← mul_left_comm]
  calc
    _ ≤ ((p:ℝ)^(-(1/3):ℝ) / p) * (p:ℝ)^(1/12:ℝ) :=
      mul_le_mul hwidth hfactor (mul_pos (exp_pos _) (R_pos hl0)).le (by positivity)
    _ = _ := by
      rw [← rpow_sub_one hp0.ne', ← rpow_add hp0]
      norm_num

namespace Regular
variable {N : ℕ} (h : Regular N)
include h

theorem levelCost_tail :
    ∀ᶠ k : ℕ in atTop, ∀ p : Root, k ≤ p.val → ∀ n,
      levelCost (firstSection p) n ≤ ENNReal.ofReal ((p.val:ℝ)^(-(7/6):ℝ)) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and
    ((log_label_tendsto.eventually (eventually_ge_atTop 10)).and
      ((rho_tendsto.comp log_label_tendsto).eventually
        (ge_mem_nhds (show (0:ℝ) < 1/1000 by norm_num)))))
  filter_upwards [eventually_ge_atTop P] with k hk p hp n
  obtain ⟨hpN,hL,hr⟩ := hP p.val (hk.trans hp)
  have hp1 := h.large hpN
  have hp0 := one_pos.trans hp1
  have hnode : node 0 p.val univ ≤ ENNReal.ofReal ((p.val:ℝ)^(-(5/4):ℝ)) := by
    rw [h.node_univ (h.two.trans hpN), h.pathMass_eq (exp_ge_one _) hpN]
    exact ENNReal.ofReal_le_ofReal ((h.mass_bounds (exp_ge_one _) hpN).2.trans
      (root_tail hL hr hp1))
  let c : ℝ≥0∞ := ENNReal.ofReal ((p.val:ℝ)^(1/12:ℝ))
  have hcell (q : labels (firstSection p) n) :
      cost (ediam (cell (firstSection p) n q)) ≤ c * node 0 p.val (cell (firstSection p) n q) := by
    have hqp : p.val ≤ q.val := by
      obtain ⟨A,ha,e,e'⟩ := actual_label p q
      rw [e,e']
      exact label_ge_first ha n
    obtain ⟨hqN,hqL,hqr⟩ := hP q.val ((hk.trans hp).trans hqp)
    refine (h.cell_cost_ratio p q hqN (by linarith)).trans (mul_le_mul_left ?_ _)
    apply ENNReal.ofReal_le_ofReal
    rw [rpow_def_of_pos hp0, exp_le_exp]
    have ht := log_le_log (show 0 < (p.val:ℝ)+1 by positivity)
      (show (p.val:ℝ)+1 ≤ (p.val:ℝ)*2 by linarith)
    rw [log_mul hp0.ne' (by norm_num)] at ht
    have hb : 0 ≤ log ((p.val:ℝ)+1) := log_nonneg (by linarith)
    refine (mul_le_mul_of_nonneg_right hqr (by positivity : 0 ≤ 1 + log ((p.val:ℝ)+1))).trans ?_
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (total_bound hcell).trans ((mul_le_mul_right hnode c).trans ?_)
  unfold c
  rw [← ENNReal.ofReal_mul (by positivity), ← rpow_add hp0]
  norm_num

theorem first_majorant (p : Root) : ∃ b : ℝ≥0∞, b < ∞ ∧ ∀ n,
    levelCost (firstSection p) n ≤ b := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.cylinderBound p 2 (by norm_num) (by norm_num))
  refine ⟨(∑ i ∈ Finset.range k, levelCost (firstSection p) i) + 2 * node 0 p.val univ,
    ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun i _ => first_cost_lt_top p i),
      ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩, fun n => ?_⟩
  rcases lt_or_ge n k with hn | hn
  · exact le_add_right (Finset.single_le_sum (fun _ _ => bot_le)
      (Finset.mem_range.mpr hn))
  · exact le_add_left (total_bound (hk n hn))

/-- Summable domination, uniform over all levels. -/
theorem majorant : ∃ b : Root → ℝ≥0∞, (∑' p, b p) < ∞ ∧
    ∀ p n, levelCost (firstSection p) n ≤ b p := by
  classical
  obtain ⟨k,hk⟩ := h.levelCost_tail.exists
  choose a ha hdom using h.first_majorant
  let S : Set Root := {p | p.val < k}
  have hf : S.Finite := (finite_Iio k).preimage Subtype.val_injective.injOn
  let b : Root → ℝ≥0∞ := S.indicator a
  have hb : (∑' p, b p) < ∞ := by
    rw [tsum_eq_sum (s := hf.toFinset)]
    · exact ENNReal.sum_lt_top.mpr fun p hp => by
        simpa only [b, indicator_of_mem (hf.mem_toFinset.mp hp)] using ha p
    · exact fun p hp => indicator_of_notMem (fun h => hp (hf.mem_toFinset.mpr h)) a
  refine ⟨fun p => b p + ENNReal.ofReal ((p.val:ℝ)^(-(7/6):ℝ)), ?_, fun p n => ?_⟩
  · have hs := (Real.summable_nat_rpow.mpr (show -(7/6:ℝ) < -1 by norm_num)).comp_injective
      (show Function.Injective (fun p : Root => p.val) from Subtype.val_injective)
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hb,hs.tsum_ofReal_lt_top⟩
  · rcases lt_or_ge p.val k with hp | hp
    · exact le_add_right (by rw [show b p = a p from indicator_of_mem (show p ∈ S from hp) a]
                             exact hdom p n)
    · exact le_add_left (hk p hp n)

theorem hausdorff_lt_top : hausdorff K < ∞ := by
  obtain ⟨b,hf,hd⟩ := h.majorant
  have hu : hausdorff K ≤ liminf (levelCost K) atTop :=
    Measure.mkMetric_le_liminf_tsum K _ mesh_tendsto (cell K)
      (.of_forall (cell_mesh K)) (.of_forall (cells_cover (Subset.refl K))) cost
  refine hu.trans_lt (lt_of_le_of_lt (liminf_le_of_le ?_ ?_) hf)
  · isBoundedDefault
  · intro x hx
    obtain ⟨n,hn⟩ := hx.exists
    rw [split_levelCost] at hn
    exact hn.trans (ENNReal.tsum_le_tsum fun p => hd p n)

theorem identify_of_sharp (hs : ∀ p : Root, SharpBound (node 0 p.val) cost) :
    (0 < hausdorff K ∧ hausdorff K < ∞) ∧
    Measure.sum (fun p : Root => node 0 p.val) = hausdorff.restrict K ∧
    Tendsto (levelCost K) atTop (𝓝 (hausdorff K)) := by
  obtain ⟨b,hb,hd⟩ := h.majorant
  exact global_identification _ h.node_root_ae h.node_pos hs h.cylinderBound b hb hd

end Regular
end MillsMeasure
