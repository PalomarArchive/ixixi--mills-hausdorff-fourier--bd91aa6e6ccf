module

public import MillsMeasure.Majorant

/-! Limit of the actual covers, without any hypothesis on arbitrary intervals. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped ENNReal Topology
namespace MillsMeasure

theorem err_tendsto : Tendsto (fun p : ℕ => err p) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop_mono' atTop _ log_label_tendsto
  filter_upwards [log_label_tendsto.eventually (eventually_ge_atTop 1)] with p hp
  exact le_self_pow₀ hp (by decide : 2 ≠ 0)

private theorem near_one {a b : ℝ≥0∞} (h : a < b) :
    ∃ c : ℝ≥0∞, 1 < c ∧ c < ∞ ∧ c * a < b := by
  have ht : Tendsto (fun c : ℝ≥0∞ => c) (𝓝[>] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' := ENNReal.Tendsto.mul_const (b := a) ht (Or.inl one_ne_zero)
  rw [one_mul] at ht'
  have hgt : ∀ᶠ c : ℝ≥0∞ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  exact (hgt.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ENNReal.one_lt_top)).and (ht'.eventually (gt_mem_nhds h)))).exists

def branchMeasure (p : Root) := node 0 p.val
instance (p : Root) : IsFiniteMeasure (branchMeasure p) := by unfold branchMeasure; infer_instance
def pathMeasure := Measure.sum branchMeasure

namespace Regular
variable {N : ℕ} (h : Regular N)
include h

theorem cell_upper (p : Root) {n : ℕ} (q : labels (firstSection p) n)
    (hq : N ≤ q.val) (hl : 1 ≤ log q.val) :
    node 0 p.val (cell (firstSection p) n q) ≤
      ENNReal.ofReal (exp (9 * err q.val)) * cost (ediam (cell (firstSection p) n q)) := by
  have hp := h.large hq
  have hm := exp_ge_one n
  have hw := width_pos (one_pos.trans_le hm) (one_pos.trans hp)
  have hlog := (width_log_bounds hm hp).1
  have hr := R_mono hl hlog
  rw [h.node_cell_mass, h.pathMass_eq hm hq]
  unfold cell
  rw [cost_cylinder (one_pos.trans_le hm) (one_pos.trans hp), ← ENNReal.ofReal_mul (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((h.mass_bounds hm hq).2.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr hw.le) (exp_pos _).le))

theorem branch_sum_cells (p : Root) (n : ℕ) :
    node 0 p.val univ =
      ∑' q : labels (firstSection p) n, node 0 p.val (cell (firstSection p) n q) := by
  rw [← measure_iUnion (cells_disjoint _ _) (fun _ => measurableSet_Ioc)]
  refine le_antisymm (measure_mono_ae ?_) (measure_mono (subset_univ _))
  filter_upwards [h.node_root_ae p] with x hx
  exact fun _ => cells_cover (show firstSection p ⊆ K from inter_subset_left) n hx

theorem branch_limit (p : Root) :
    Tendsto (levelCost (firstSection p)) atTop (𝓝 (node 0 p.val univ)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c,hc,-,hc'⟩ := near_one ha
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (exp (9 * err k))) atTop (𝓝 1) := by
      simpa using ENNReal.tendsto_ofReal (err_tendsto.const_mul 9).rexp
    obtain ⟨k,hk⟩ := eventually_atTop.mp ((ht.eventually (gt_mem_nhds hc)).and
      ((eventually_ge_atTop N).and (log_label_tendsto.eventually (eventually_ge_atTop 1))))
    filter_upwards [eventually_ge_atTop k] with n hn
    by_contra! hn'
    apply hc'.not_ge
    refine le_trans ?_ (mul_le_mul_right hn' c)
    rw [h.branch_sum_cells p n, levelCost, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro q
    have hq : k ≤ q.val := by
      obtain ⟨A,ha,-,e⟩ := actual_label p q
      rw [e]
      exact hn.trans ((Nat.le_add_right n 2).trans (label_large ha _))
    obtain ⟨hu,hn',hl⟩ := hk q.val hq
    exact (h.cell_upper p q hn' hl).trans (mul_le_mul_left hu.le _)
  · obtain ⟨c,hc,hcf,hc'⟩ := near_one hb
    filter_upwards [h.cylinderBound p c hc hcf] with n hn
    exact (total_bound hn).trans_lt hc'

theorem path_limit : Tendsto (levelCost K) atTop (𝓝 (pathMeasure univ)) := by
  obtain ⟨b,hb,hd⟩ := h.majorant
  have ht := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n p => levelCost (firstSection p) n) (f := fun p => node 0 p.val univ)
    b (fun _ => measurable_of_countable _) (fun n => ae_of_all _ fun p => hd p n)
    (by rw [lintegral_count]; exact hb.ne) (ae_of_all _ fun p => h.branch_limit p)
  simp only [lintegral_count, ← split_levelCost] at ht
  rw [pathMeasure, Measure.sum_apply _ MeasurableSet.univ]
  exact ht

theorem path_mass : 0 < pathMeasure univ ∧ pathMeasure univ < ∞ := by
  obtain ⟨b,hb,hd⟩ := h.majorant
  constructor
  · obtain ⟨x,hx⟩ := K_nonempty
    obtain ⟨p,-⟩ := mem_iUnion.mp (cells_cover (Subset.refl K) 0 hx)
    rw [pathMeasure, Measure.sum_apply _ MeasurableSet.univ]
    exact (h.node_pos p).trans_le (ENNReal.le_tsum (f := fun p => branchMeasure p univ) p)
  · refine (le_of_tendsto h.path_limit (Eventually.of_forall fun n => ?_)).trans_lt hb
    rw [split_levelCost]
    exact ENNReal.tsum_le_tsum fun p => hd p n

theorem hausdorff_le_path : hausdorff K ≤ pathMeasure univ := by
  rw [← h.path_limit.liminf_eq]
  exact Measure.mkMetric_le_liminf_tsum K _ mesh_tendsto (cell K)
    (.of_forall (cell_mesh K)) (.of_forall (cells_cover (Subset.refl K))) cost

end Regular
end MillsMeasure
