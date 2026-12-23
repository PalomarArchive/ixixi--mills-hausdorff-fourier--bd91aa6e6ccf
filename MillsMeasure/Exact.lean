module

public import MillsMeasure.Sharp

/-! Exact identification on the whole set and on every nonempty prefix.
Only the quantitative prime input is used in this module. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

def prefixSet (j p : ℕ) := K ∩ cylinder (exponent j) p

theorem nested {A : ℝ} (ha : A ∈ W₃) {j n : ℕ} (hjn : j ≤ n) :
    cylinder (exponent n) (label A n) ⊆ cylinder (exponent j) (label A j) := by
  induction n, hjn using Nat.le_induction with
  | base => exact Subset.rfl
  | succ n _ ih => exact (Subset.trans Ioc_subset_Icc_self
      (child_frame (ha.2 n) (label_step ha n) n)).trans ih

theorem prefix_label {j p : ℕ} (hp : p ∈ labels K j) :
    ∃ A ∈ W₃, label A j = p := by
  obtain ⟨_,⟨A,ha,rfl⟩,hc⟩ := hp.2
  exact ⟨A,ha,(mem_cylinder_iff (one_pos.trans ha.1) hp.1 j).mp hc⟩

theorem label_mem {A : ℝ} (ha : A ∈ W₃) (j : ℕ) : label A j ∈ labels K j := by
  have hA := one_pos.trans ha.1
  exact ⟨(ha.2 _).pos,A⁻¹,⟨A,ha,rfl⟩,(mem_cylinder_iff hA (ha.2 _).pos j).mpr rfl⟩

theorem prefix_inside {j n p q : ℕ} (hn : j ≤ n)
    (hq : q ∈ labels (prefixSet j p) n) (hp : 0 < p) :
    cylinder (exponent n) q ⊆ cylinder (exponent j) p := by
  obtain ⟨_,⟨⟨A,ha,rfl⟩,h₁⟩,h₂⟩ := hq.2
  have ha' := one_pos.trans ha.1
  rw [← (mem_cylinder_iff ha' hq.1 n).mp h₂, ← (mem_cylinder_iff ha' hp j).mp h₁]
  exact nested ha hn

theorem exact_gauge_of_input (hs : SchoenfeldInput) :
    (0 < hausdorff K ∧ hausdorff K < ∞) ∧
    pathMeasure = hausdorff.restrict K ∧
    Tendsto (levelCost K) atTop (𝓝 (hausdorff K)) := by
  obtain ⟨N,h⟩ := regular_exists hs
  exact h.identify_of_sharp fun p => h.sharp hs (label_prime (Subset.refl K) p).two_le 0

theorem first_exact_of_input (hs : SchoenfeldInput) (p : Root) :
    (0 < hausdorff (firstSection p) ∧ hausdorff (firstSection p) < ∞) ∧
    node 0 p.val = hausdorff.restrict (firstSection p) ∧
    Tendsto (levelCost (firstSection p)) atTop (𝓝 (hausdorff (firstSection p))) := by
  obtain ⟨N,h⟩ := regular_exists hs
  exact section_identification inter_subset_left (h.node_root_ae p) (h.node_pos p)
    (h.sharp hs (label_prime (Subset.refl K) p).two_le _) (h.cylinderBound p)

theorem node_exact_of_input (hs : SchoenfeldInput) {j p : ℕ} (hp : p ∈ labels K j) :
    node j p = hausdorff.restrict (prefixSet j p) := by
  obtain ⟨N,h⟩ := regular_exists hs
  obtain ⟨A,ha,e⟩ := prefix_label hp
  let r : Root := ⟨_, label_mem ha 0⟩
  have he : node 0 (label A 0) = hausdorff.restrict (firstSection r) :=
    (first_exact_of_input hs r).2.1
  rw [← e, ← h.node_iterate ha j, he]
  rw [Measure.restrict_restrict (show MeasurableSet (cylinder (exponent j) (label A j))
    from measurableSet_Ioc)]
  congr 1
  ext x
  exact ⟨fun hx => ⟨hx.2.1,hx.1⟩, fun hx => ⟨hx.2,hx.1,nested ha (Nat.zero_le j) hx.2⟩⟩

theorem exact_prefix_of_input (hs : SchoenfeldInput) {j p : ℕ} (hp : p ∈ labels K j) :
    (0 < hausdorff (prefixSet j p) ∧ hausdorff (prefixSet j p) < ∞) ∧
    node j p = hausdorff.restrict (prefixSet j p) ∧
    hausdorff (prefixSet j p) = ENNReal.ofReal (pathMass (exponent j) p) ∧
    Tendsto (levelCost (prefixSet j p)) atTop (𝓝 (hausdorff (prefixSet j p))) := by
  obtain ⟨N,h⟩ := regular_exists hs
  have hpr := label_prime (Subset.refl K) (⟨p,hp⟩ : labels K j)
  have he := node_exact_of_input hs hp
  have hm : node j p univ = hausdorff (prefixSet j p) := by
    rw [he, Measure.restrict_apply_univ]
  have heq : hausdorff (prefixSet j p) = ENNReal.ofReal (pathMass (exponent j) p) :=
    hm.symm.trans (h.node_univ hpr.two_le j)
  have hpos : 0 < hausdorff (prefixSet j p) := by
    obtain ⟨A,ha,e⟩ := prefix_label hp
    let n := j+N
    have hn : N ≤ label A n :=
      (Nat.le_add_left _ _).trans ((Nat.le_add_right n 2).trans (label_large ha n))
    have hsub : prefixSet n (label A n) ⊆ prefixSet j p := by
      rw [← e]
      exact inter_subset_inter_right _ (nested ha (Nat.le_add_right _ _))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [← Measure.restrict_apply_univ, ← node_exact_of_input hs (label_mem ha n),
      h.node_univ (p := label A n) (ha.2 n).two_le, h.pathMass_eq (exp_ge_one _) hn]
    exact ENNReal.ofReal_pos.mpr (h.mass_pos (exp_ge_one _) hn)
  refine ⟨⟨hpos,hm ▸ measure_lt_top (node j p) univ⟩,he,heq,?_⟩
  have hsupp : ∀ᵐ x ∂node j p, x ∈ prefixSet j p := by
    rw [he]
    exact ae_restrict_mem (compact_cylinder j hp.1).measurableSet
  rw [← hm]
  apply levelCost_limit (show prefixSet j p ⊆ K from inter_subset_left) hsupp (h.sharp hs hpr.two_le _)
  intro c hc hc'
  obtain ⟨A,ha,e⟩ := prefix_label hp
  let r : Root := ⟨_,label_mem ha 0⟩
  have hsub : prefixSet j p ⊆ firstSection r := by
    rw [← e]
    exact inter_subset_inter_right _ (nested ha (Nat.zero_le _))
  filter_upwards [eventually_ge_atTop j, h.cylinderBound r c hc hc'] with n hn hc'' q
  let q' : labels (firstSection r) n :=
    ⟨q.val,q.property.1,q.property.2.mono (inter_subset_inter_left _ hsub)⟩
  have hrest : (node 0 r.val).restrict (cylinder (exponent j) p) = node j p := by
    rw [← e]
    exact h.node_iterate ha j
  have he' : node j p (cell (prefixSet j p) n q) = node 0 r.val (cell (firstSection r) n q') := by
    rw [← hrest, Measure.restrict_apply (show MeasurableSet (cell _ _ _) from measurableSet_Ioc),
      inter_eq_self_of_subset_left (show cell (prefixSet j p) n q ⊆ cylinder (exponent j) p from
        prefix_inside hn q.property hp.1)]
    rfl
  rw [he']
  exact hc'' q'

end MillsMeasure
