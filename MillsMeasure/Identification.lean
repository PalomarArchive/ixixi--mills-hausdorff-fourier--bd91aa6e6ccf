module

public import MillsMeasure.Paths
public import MillsMeasure.GaugeMeasure

/-! Application to the actual countable family of reciprocal cylinders. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric Real
open scoped ENNReal Topology
namespace MillsMeasure

/-- Positive integer labels whose cylinders meet S. For S ⊆ K they are prime. -/
def labels (S : Set ℝ) (n : ℕ) : Set ℕ :=
  {p | 0 < p ∧ (S ∩ cylinder (exponent n) p).Nonempty}

def cell (S : Set ℝ) (n : ℕ) (p : labels S n) : Set ℝ :=
  cylinder (exponent n) p.val

def levelCost (S : Set ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑' p : labels S n, cost (ediam (cell S n p))

variable {S : Set ℝ} {n : ℕ}

theorem label_prime (hS : S ⊆ K) (p : labels S n) : Nat.Prime p.val := by
  obtain ⟨x, hx, hc⟩ := p.property.2
  obtain ⟨A, hw, rfl⟩ := hS hx
  rw [← (mem_cylinder_iff (one_pos.trans hw.1) p.property.1 n).mp hc]
  exact hw.2 n

theorem cells_cover (hS : S ⊆ K) (n : ℕ) : S ⊆ ⋃ p, cell S n p := by
  intro x hx
  obtain ⟨A, hw, rfl⟩ := hS hx
  have hp := (hw.2 n).pos
  have hc := (mem_cylinder_iff (one_pos.trans hw.1) hp n).mpr rfl
  exact mem_iUnion.mpr ⟨⟨_, hp, _, hx, hc⟩, hc⟩

theorem cells_disjoint (S : Set ℝ) (n : ℕ) : Pairwise (Function.onFun Disjoint (cell S n)) := by
  have hm : 0 < (exponent n : ℝ) := by exact_mod_cast exponent_pos n
  have hd : ∀ p q : labels S n, p.val < q.val → Disjoint (cell S n p) (cell S n q) := by
    intro p q h
    have hl : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.1
    exact Disjoint.symm (Ioc_disjoint_Ioc_of_le ((edge_anti hm).antitoneOn
      (add_pos hp one_pos) ((add_pos hp one_pos).trans_le hl) hl))
  intro p q h
  rcases (show p.val ≠ q.val from fun e => h (Subtype.ext e)).lt_or_gt with h' | h'
  · exact hd p q h'
  · exact (hd q p h').symm

theorem cell_mesh (S : Set ℝ) (n : ℕ) (p : labels S n) :
    ediam (cell S n p) ≤ ENNReal.ofReal (exponent n : ℝ)⁻¹ := by
  have hm : 0 < (exponent n : ℝ) := by exact_mod_cast exponent_pos n
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.1
  have he : edge (exponent n) p.val ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr (one_div_pos.mpr hm).le)
  unfold cell cylinder
  rw [Real.ediam_Ioc]
  apply ENNReal.ofReal_le_ofReal
  refine (width_bounds hm (one_pos.trans_le hp)).2.trans ?_
  rw [← one_div]
  exact div_le_div₀ zero_le_one he hm (le_mul_of_one_le_right hm.le hp)

theorem mesh_tendsto : Tendsto (fun n => ENNReal.ofReal (exponent n : ℝ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n => (exponent n : ℝ)) atTop atTop := by
    simpa [exponent, Function.comp_def] using (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  simpa using ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp h)

/-- Only one direction of the cylinder asymptotic is needed here. -/
def CylinderBound (μ : Measure ℝ) (S : Set ℝ) : Prop :=
  ∀ c : ℝ≥0∞, 1 < c → c < ∞ → ∀ᶠ n in atTop, ∀ p : labels S n,
    cost (ediam (cell S n p)) ≤ c * μ (cell S n p)

theorem levelCost_limit {μ : Measure ℝ} (hS : S ⊆ K) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hb : SharpBound μ cost) (hc : CylinderBound μ S) :
    Tendsto (levelCost S) atTop (𝓝 (μ univ)) := by
  have hlow : μ univ ≤ liminf (levelCost S) atTop := by
    have ha : μ univ ≤ μ S := measure_mono_ae (by filter_upwards [hs] with x hx using fun _ => hx)
    exact (ha.trans (hb.le S)).trans (Measure.mkMetric_le_liminf_tsum S _ mesh_tendsto (cell S)
      (.of_forall (cell_mesh S)) (.of_forall (cells_cover hS)) cost)
  refine tendsto_order.mpr ⟨fun a ha => eventually_lt_of_lt_liminf (ha.trans_le hlow)
    (by isBoundedDefault), ?_⟩
  intro b h
  have ht : Tendsto (fun c : ℝ≥0∞ => c) (𝓝[>] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' := ENNReal.Tendsto.mul_const (b := μ univ) ht (Or.inl one_ne_zero)
  rw [one_mul] at ht'
  have hgt : ∀ᶠ c : ℝ≥0∞ in 𝓝[>] 1, 1 < c := self_mem_nhdsWithin
  obtain ⟨c, hc1, hct, hcb⟩ := (hgt.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds ENNReal.one_lt_top)).and (ht'.eventually (gt_mem_nhds h)))).exists
  filter_upwards [hc c hc1 hct] with n hn
  refine lt_of_le_of_lt ((ENNReal.tsum_le_tsum hn).trans ?_) hcb
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (cells_disjoint S n) (fun _ => measurableSet_Ioc)]
  exact mul_le_mul_right (measure_mono (subset_univ _)) _

/-- Conditional identification for a fixed section. The measure, its support,
the sharp interval estimate and the cylinder estimate are inputs. -/
theorem section_identification {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hS : S ⊆ K) (hs : ∀ᵐ x ∂μ, x ∈ S) (hpos : 0 < μ univ)
    (hb : SharpBound μ cost) (hc : CylinderBound μ S) :
    (0 < hausdorff S ∧ hausdorff S < ∞) ∧ μ = hausdorff.restrict S ∧
      Tendsto (levelCost S) atTop (𝓝 (hausdorff S)) := by
  obtain ⟨he, hl⟩ := identify_of_covers hs hb (cell S) mesh_tendsto (.of_forall (cell_mesh S))
    (.of_forall (cells_cover hS)) (levelCost_limit hS hs hb hc)
  refine ⟨?_, he, hl⟩
  have ht : μ univ = hausdorff S := by rw [he, Measure.restrict_apply_univ]; rfl
  rw [← ht]
  exact ⟨hpos, measure_lt_top _ _⟩

end MillsMeasure
