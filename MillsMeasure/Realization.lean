module

public import MillsMeasure.TreeMeasure
public import MillsMeasure.Global

/-! Support of the path measures, exact cylinder restrictions and positivity
for labels that actually occur. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal NNReal Topology
namespace MillsMeasure

def label (A : ℝ) (j : ℕ) := ⌊A ^ exponent j⌋₊

theorem label_step {A : ℝ} (ha : A ∈ W₃) (j : ℕ) :
    label A (j+1) ∈ children (label A j) := by
  have hx := one_pos.trans ha.1
  have hy := pow_nonneg hx.le (exponent j)
  have hq : Nat.Prime (label A (j+1)) := ha.2 _
  have he : A ^ exponent (j+1) = (A ^ exponent j)^3 := by
    rw [← pow_mul, show exponent (j+1) = exponent j * 3 from pow_succ 3 _]
  rw [mem_children]
  refine ⟨hq, lt_of_le_of_ne ?_ (fun h => Nat.Prime.not_prime_pow
    (by decide : 2 ≤ 3) (h.symm ▸ hq)), ?_⟩
  · unfold label
    rw [he]
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hy) _
  · unfold label
    rw [he, Nat.floor_lt (pow_nonneg hy _), Nat.cast_pow, Nat.cast_add_one]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) hy (by decide)

theorem label_large {A : ℝ} (ha : A ∈ W₃) (j : ℕ) : j+2 ≤ label A j := by
  induction j with
  | zero => exact (ha.2 0).two_le
  | succ j ih => exact Nat.succ_le_of_lt (ih.trans_lt (child_gt (label_step ha j)))

theorem cylinder_disjoint {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) (j : ℕ) :
    Disjoint (cylinder (exponent j) p) (cylinder (exponent j) q) := by
  have ha := (edge_anti (one_pos.trans_le (exp_ge_one j))).antitoneOn
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rcases hne.lt_or_gt with h | h
  · exact Disjoint.symm (Ioc_disjoint_Ioc_of_le
      (ha (add_pos hp' one_pos) hq' (by exact_mod_cast h)))
  · exact Ioc_disjoint_Ioc_of_le (ha (add_pos hq' one_pos) hp' (by exact_mod_cast h))

def node (j p : ℕ) : Measure ℝ := (tree j p : Measure ℝ)
instance (j p : ℕ) : IsFiniteMeasure (node j p) := by unfold node; infer_instance

namespace Regular
variable {N p q : ℕ} (h : Regular N)
include h

theorem node_univ (hp : 2 ≤ p) (j : ℕ) :
    node j p univ = ENNReal.ofReal (pathMass (exponent j) p) := by
  unfold node
  rw [← FiniteMeasure.ennreal_mass, (h.tree_limit hp j).2.1]
  rfl

theorem node_apply (hp : 2 ≤ p) (j : ℕ) (A : Set ℝ) :
    node j p A = ∑ q ∈ children p, node (j+1) q A := by
  unfold node
  simp only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, h.tree_conserve hp j,
    eval_sum, ENNReal.ofNNReal_finsetSum]

theorem node_ae (hp : Nat.Prime p) (j : ℕ) :
    ∀ᵐ x ∂node j p, x ∈ cylinder (exponent j) p := by
  rw [ae_iff, h.node_apply hp.two_le]
  apply Finset.sum_eq_zero
  intro q hq
  have hn := (FiniteMeasure.null_iff_toMeasure_null _ _).mp
    (h.tree_limit (hp.two_le.trans (child_gt hq).le) (j+1)).2.2
  exact measure_mono_null (compl_subset_compl.mpr (child_frame hp hq j)) hn

theorem node_restrict (hp : Nat.Prime p) (hq : q ∈ children p) (j : ℕ) :
    (node j p).restrict (cylinder (exponent (j+1)) q) = node (j+1) q := by
  have hprime := (mem_children.mp hq).1
  ext A hA
  rw [Measure.restrict_apply hA, h.node_apply hp.two_le, Finset.sum_eq_single_of_mem q hq]
  · exact measure_congr (by
      filter_upwards [h.node_ae hprime (j+1)] with x hx
      simp [hx])
  · intro r hr hrq
    have hpr := (mem_children.mp hr).1
    have hd := cylinder_disjoint hpr.pos hprime.pos hrq (j+1)
    apply measure_mono_null _ (ae_iff.mp (h.node_ae hpr (j+1)))
    exact fun _ hx hmem => Set.disjoint_left.mp hd hmem hx.2

theorem node_iterate {A : ℝ} (ha : A ∈ W₃) (n : ℕ) :
    (node 0 (label A 0)).restrict (cylinder (exponent n) (label A n)) =
      node n (label A n) := by
  induction n with
  | zero => exact Measure.restrict_eq_self_of_ae_mem (h.node_ae (ha.2 _) _)
  | succ n ih =>
    have hl := label_step ha n
    have hsub : cylinder (exponent (n+1)) (label A (n+1)) ⊆
        cylinder (exponent n) (label A n) :=
      Subset.trans Ioc_subset_Icc_self (child_frame (ha.2 _) hl n)
    rw [← h.node_restrict (p := label A n) (ha.2 n) hl n, ← ih, Measure.restrict_restrict (show MeasurableSet (cylinder (exponent (n+1)) (label A (n+1))) from measurableSet_Ioc),
      inter_eq_self_of_subset_left hsub]

theorem node_tail (hp : Nat.Prime p) (j k : ℕ) :
    ∀ᵐ x ∂node j p, ∃ q : ℕ, q.Prime ∧ x ∈ cylinder (exponent (j+k)) q := by
  induction k generalizing j p with
  | zero => exact (h.node_ae hp j).mono fun x hx => ⟨p,hp,hx⟩
  | succ k ih =>
    rw [ae_iff, h.node_apply hp.two_le]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [show j+(k+1) = j+1+k by omega]
    exact ae_iff.mp (ih (mem_children.mp hq).1 (j+1))

theorem node_root_ae (p : Root) :
    ∀ᵐ x ∂node 0 p.val, x ∈ firstSection p := by
  have hp := label_prime (Subset.refl K) p
  filter_upwards [h.node_ae hp 0, ae_all_iff.mpr (h.node_tail hp 0)] with x hx htail
  have hx0 := (edge_pos _ (show (0:ℝ) < p.val + 1 by positivity)).trans hx.1
  have hx1 : x < 1 := hx.2.trans_lt (rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr (one_div_pos.mpr
      (one_pos.trans_le (exp_ge_one _)))))
  refine ⟨⟨x⁻¹, ⟨(one_lt_inv₀ hx0).mpr hx1, fun n => ?_⟩, inv_inv x⟩,hx⟩
  obtain ⟨q,hq,hm⟩ := htail n
  rw [zero_add] at hm
  rw [(mem_cylinder_iff (inv_pos.mpr hx0) hq.pos n).mp (by simpa using hm)]
  exact hq

theorem node_cell (p : Root) {n : ℕ} (q : labels (firstSection p) n) :
    (node 0 p.val).restrict (cell (firstSection p) n q) = node n q.val := by
  obtain ⟨x, ⟨⟨A,ha,rfl⟩, he⟩,hc⟩ := q.property.2
  have ha' := one_pos.trans ha.1
  change (node 0 p.val).restrict (cylinder (exponent n) q.val) = _
  rw [← (mem_cylinder_iff ha' p.property.1 0).mp he,
    ← (mem_cylinder_iff ha' q.property.1 n).mp hc]
  exact h.node_iterate ha n

theorem node_cell_mass (p : Root) {n : ℕ} (q : labels (firstSection p) n) :
    node 0 p.val (cell (firstSection p) n q) =
      ENNReal.ofReal (pathMass (exponent n) q.val) := by
  rw [← Measure.restrict_apply_univ, h.node_cell p q,
    h.node_univ (label_prime (show firstSection p ⊆ K from inter_subset_left) q).two_le]

theorem node_pos (p : Root) : 0 < node 0 p.val univ := by
  obtain ⟨x,hx⟩ := p.property.2
  obtain ⟨q,hq⟩ := mem_iUnion.mp (cells_cover (show firstSection p ⊆ K from inter_subset_left)
    N (show x ∈ firstSection p from hx))
  have hqN : N ≤ q.val := by
    obtain ⟨A,ha,rfl⟩ := hx.1
    rw [← (mem_cylinder_iff (one_pos.trans ha.1) q.property.1 N).mp hq]
    exact (Nat.le_add_right N 2).trans (label_large ha _)
  refine lt_of_lt_of_le ?_ (measure_mono (subset_univ (cell (firstSection p) N q)))
  rw [h.node_cell_mass p q, h.pathMass_eq (exp_ge_one _) hqN]
  exact ENNReal.ofReal_pos.mpr (h.mass_pos (exp_ge_one _) hqN)

end Regular
end MillsMeasure
