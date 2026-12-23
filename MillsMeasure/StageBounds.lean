module

public import MillsMeasure.Density

/-! Finiteness at every stage and two-sided cell comparison with relative
error tending to zero, uniformly even when the first label varies. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
namespace MillsMeasure

def Admissible (S : Set ℝ) : Prop :=
  S = K ∨ ∃ j p : ℕ, p ∈ labels K j ∧ S = prefixSet j p

theorem admissible_K : Admissible K := Or.inl rfl

variable {S : Set ℝ}

theorem Admissible.subset (h : Admissible S) : S ⊆ K := by
  rcases h with rfl | ⟨_,_,_,rfl⟩
  · exact Subset.rfl
  · exact inter_subset_left

theorem Admissible.measurableSet (h : Admissible S) : MeasurableSet S := by
  rcases h with rfl | ⟨j,p,hp,rfl⟩
  · exact measurable_K
  · exact (compact_cylinder j hp.1).measurableSet

theorem Admissible.full_cells (h : Admissible S) :
    ∀ᶠ n : ℕ in atTop, ∀ q : labels S n, K ∩ cell S n q ⊆ S := by
  rcases h with rfl | ⟨j,p,hp,rfl⟩
  · exact Eventually.of_forall fun _ _ => inter_subset_left
  filter_upwards [eventually_ge_atTop j] with n hn q
  exact inter_subset_inter_right _ (prefix_inside hn q.property hp.1)

theorem to_K_label (h : S ⊆ K) {n : ℕ} (q : labels S n) : q.val ∈ labels K n :=
  ⟨q.property.1,q.property.2.mono (inter_subset_inter_left _ h)⟩

theorem stage_comparison (hs : SchoenfeldInput) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ p : ℕ in atTop, ∀ n, p ∈ labels K n →
      background n (cylinder (exponent n) p) ≤
        ENNReal.ofReal c * hausdorff (prefixSet n p) ∧
      hausdorff (prefixSet n p) ≤
        ENNReal.ofReal c * background n (cylinder (exponent n) p) := by
  obtain ⟨N,h⟩ := regular_exists hs
  filter_upwards [large_eventually N,inflation_tendsto.eventually (ge_mem_nhds hc)]
    with p hp hi n hpn
  have he := err_nonneg p
  have hw := weight_pos (one_pos.trans_le (exp_ge_one n)) (h.large hp.threshold)
  have hc0 := one_pos.trans hc
  obtain ⟨ha,hb⟩ := background_bounds (h.large hp.threshold) hp.log_ge hp.ratio n
  rw [(exact_prefix_of_input hs hpn).2.2.1,h.pathMass_eq (exp_ge_one n) hp.threshold]
  obtain ⟨hl,hu⟩ := h.mass_bounds (exp_ge_one n) hp.threshold
  constructor
  · rw [← ENNReal.ofReal_mul hc0.le]
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul hi hl (h.sandwich (exp_ge_one _) hp.threshold).1.le hc0.le)
    rw [inflation, lower, ← mul_assoc, ← exp_add, show 10 * err p + -(9 * err p) = err p by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (err p)]) hw.le
  · refine le_trans ?_ (mul_le_mul_right ha (ENNReal.ofReal c))
    rw [← ENNReal.ofReal_mul hc0.le]
    exact ENNReal.ofReal_le_ofReal (hu.trans (mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (show 9 * err p ≤ 10 * err p by linarith)).trans hi) hw.le))

theorem stage_finite (hs : SchoenfeldInput) (h : S ⊆ K) (n : ℕ) :
    IsFiniteMeasure (stage S n) := by
  classical
  obtain ⟨P,hP⟩ := eventually_atTop.mp (stage_comparison hs (by norm_num : (1:ℝ) < 2))
  let T : Set (labels S n) := {q | q.val < P}
  have hf : T.Finite := (finite_Iio P).preimage Subtype.val_injective.injOn
  let a (q : labels S n) := background n (cell S n q)
  have ht : (∑' q, T.indicator a q) < ∞ := by
    rw [tsum_eq_sum (s := hf.toFinset)]
    · apply ENNReal.sum_lt_top.mpr
      intro q hq
      rw [indicator_of_mem (hf.mem_toFinset.mp hq)]
      exact background_finite (by exact_mod_cast (label_prime h q).one_lt) n
    · exact fun q hq => indicator_of_notMem (fun h => hq (hf.mem_toFinset.mpr h)) a
  have hh : (∑' q : labels S n, hausdorff (prefixSet n q.val)) < ∞ := by
    have hd : Pairwise (Function.onFun Disjoint fun q : labels S n => prefixSet n q.val) :=
      fun _ _ ne => (cells_disjoint S n ne).mono inter_subset_right inter_subset_right
    rw [← measure_iUnion hd (fun q => (compact_cylinder n q.property.1).measurableSet)]
    exact (measure_mono (iUnion_subset fun _ => inter_subset_left)).trans_lt
      (exact_gauge_of_input hs).1.2
  constructor
  rw [stage,Measure.restrict_apply_univ,band,measure_iUnion (cells_disjoint S n)
    (fun _ => measurableSet_Ioc)]
  refine lt_of_le_of_lt (b := ∑' q : labels S n, (T.indicator a q +
    ENNReal.ofReal 2 * hausdorff (prefixSet n q.val))) (ENNReal.tsum_le_tsum fun q => ?_) ?_
  · rcases lt_or_ge q.val P with hq | hq
    · exact le_add_right (by rw [indicator_of_mem (show q ∈ T from hq)])
    · exact le_add_left (hP _ hq n (to_K_label h q)).1
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.add_lt_top.mpr ⟨ht, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh⟩

theorem Admissible.stage_ratio (h : Admissible S) (hs : SchoenfeldInput) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ q : labels S n,
      stage S n (cell S n q) ≤ ENNReal.ofReal c * hausdorff.restrict S (cell S n q) ∧
      hausdorff.restrict S (cell S n q) ≤ ENNReal.ofReal c * stage S n (cell S n q) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (stage_comparison hs hc)
  filter_upwards [h.full_cells,eventually_ge_atTop P] with n hn hpn q
  have he : cell S n q ∩ S = prefixSet n q.val :=
    Subset.antisymm (fun _ hx => ⟨h.subset hx.2,hx.1⟩) (fun _ hx => ⟨hx.2,hn q hx⟩)
  have hq := to_K_label h.subset q
  obtain ⟨A,ha,eq⟩ := prefix_label hq
  have hpq := hpn.trans ((Nat.le_add_right n 2).trans ((label_large ha n).trans_eq eq))
  rw [stage_cell, Measure.restrict_apply (show MeasurableSet (cell S n q) from measurableSet_Ioc),
    he]
  exact hP _ hpq n hq

end MillsMeasure
