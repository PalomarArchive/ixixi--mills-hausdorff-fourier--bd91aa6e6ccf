module

public import MillsMeasure.Identification
public import MillsMeasure.Existence
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Summation over the first labels. The local estimates need not be uniform
in the first prime. Only the majorant for the level costs is global. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ENNReal
namespace MillsMeasure

private theorem floor_cube_strict {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a⌋₊ < ⌊b⌋₊) : ⌊a^3⌋₊ < ⌊b^3⌋₊ := by
  have h₁ : ⌊a^3⌋₊ < ⌊b⌋₊^3 := by
    rw [Nat.floor_lt (pow_nonneg ha _), Nat.cast_pow]
    exact pow_lt_pow_left₀ ((Nat.floor_lt ha).mp h) ha (by decide)
  have h₂ : ⌊b⌋₊^3 ≤ ⌊b^3⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hb) _
  exact h₁.trans_le h₂

theorem first_label_unique {A B : ℝ} (ha : 0 < A) (hb : 0 < B) {n : ℕ}
    (h : ⌊A ^ exponent n⌋₊ = ⌊B ^ exponent n⌋₊) :
    ⌊A ^ exponent 0⌋₊ = ⌊B ^ exponent 0⌋₊ := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    rw [show exponent (n + 1) = exponent n * 3 from pow_succ 3 _, pow_mul, pow_mul] at h
    rcases lt_trichotomy ⌊A ^ exponent n⌋₊ ⌊B ^ exponent n⌋₊ with h' | h' | h'
    · exact (floor_cube_strict (pow_nonneg ha.le _) (pow_nonneg hb.le _) h').ne h |>.elim
    · exact h'
    · exact (floor_cube_strict (pow_nonneg hb.le _) (pow_nonneg ha.le _) h').ne h.symm |>.elim

abbrev Root := ↥(labels K 0)
def firstSection (p : Root) : Set ℝ := K ∩ cell K 0 p

theorem firstSection_compact (p : Root) : IsCompact (firstSection p) :=
  compact_cylinder 0 p.property.1

theorem firstSection_disjoint : Pairwise (Function.onFun Disjoint firstSection) :=
  fun _ _ h => (cells_disjoint K 0 h).mono inter_subset_right inter_subset_right

theorem firstSection_union : ⋃ p, firstSection p = K := by
  unfold firstSection
  rw [← inter_iUnion, inter_eq_self_of_subset_left (cells_cover (Subset.refl K) 0)]

private theorem split_labels (n : ℕ) : labels K n = ⋃ p, labels (firstSection p) n := by
  ext q
  constructor
  · rintro ⟨h, x, hx, hx'⟩
    obtain ⟨p, hp⟩ := mem_iUnion.mp (cells_cover (Subset.refl K) 0 hx)
    exact mem_iUnion.mpr ⟨p, h, x, ⟨hx, hp⟩, hx'⟩
  · intro h
    obtain ⟨p, hq, x, hx, hx'⟩ := mem_iUnion.mp h
    exact ⟨hq, x, hx.1, hx'⟩

private theorem disjoint_labels (n : ℕ) :
    univ.PairwiseDisjoint (fun p => labels (firstSection p) n) := by
  rw [pairwiseDisjoint_iff]
  rintro p - q - ⟨r, ⟨hr, x, hx, hrx⟩, ⟨-, y, hy, hry⟩⟩
  obtain ⟨⟨A, ha, rfl⟩, hpx⟩ := hx
  obtain ⟨⟨B, hb, rfl⟩, hqy⟩ := hy
  have ha' := one_pos.trans ha.1
  have hb' := one_pos.trans hb.1
  have e := first_label_unique ha' hb' (((mem_cylinder_iff ha' hr n).mp hrx).trans
    ((mem_cylinder_iff hb' hr n).mp hry).symm)
  exact Subtype.ext (((mem_cylinder_iff ha' p.property.1 0).mp hpx).symm.trans
    (e.trans ((mem_cylinder_iff hb' q.property.1 0).mp hqy)))

theorem split_levelCost (n : ℕ) :
    levelCost K n = ∑' p : Root, levelCost (firstSection p) n := by
  unfold levelCost cell
  rw [split_labels]
  exact ENNReal.tsum_biUnion (f := fun q : ℕ => cost (ediam (cylinder (exponent n) q)))
    (disjoint_labels n)

/-- Global form of (G5). Neither the interval nor the cylinder error has to be
uniform across roots. The sum of the dominating sequence must be finite. -/
theorem global_identification
    (μ : Root → Measure ℝ) [∀ p, IsFiniteMeasure (μ p)]
    (hs : ∀ p, ∀ᵐ x ∂μ p, x ∈ firstSection p) (hp : ∀ p, 0 < μ p univ)
    (hb : ∀ p, SharpBound (μ p) cost) (hc : ∀ p, CylinderBound (μ p) (firstSection p))
    (b : Root → ℝ≥0∞) (hbfin : (∑' p, b p) < ∞)
    (hdom : ∀ p n, levelCost (firstSection p) n ≤ b p) :
    (0 < hausdorff K ∧ hausdorff K < ∞) ∧
    Measure.sum μ = hausdorff.restrict K ∧ Tendsto (levelCost K) atTop (𝓝 (hausdorff K)) := by
  have hloc (p : Root) := section_identification (S := firstSection p)
    inter_subset_left (hs p) (hp p) (hb p) (hc p)
  have hm (p : Root) := (firstSection_compact p).measurableSet
  have he : hausdorff K = ∑' p : Root, hausdorff (firstSection p) :=
    firstSection_union ▸ measure_iUnion firstSection_disjoint hm
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := Measure.count)
    (F := fun n p => levelCost (firstSection p) n) (f := fun p => hausdorff (firstSection p))
    b (fun _ => measurable_of_countable _) (fun n => ae_of_all _ fun p => hdom p n)
    (by rw [lintegral_count]; exact hbfin.ne) (ae_of_all _ fun p => (hloc p).2.2)
  simp only [lintegral_count, ← split_levelCost, ← he] at hlim
  refine ⟨⟨?_, ?_⟩, ?_, hlim⟩
  · obtain ⟨x, hx⟩ := K_nonempty
    obtain ⟨p, -⟩ := mem_iUnion.mp (cells_cover (Subset.refl K) 0 hx)
    exact (hloc p).1.1.trans_le (measure_mono inter_subset_left)
  · exact lt_of_le_of_lt (le_of_tendsto hlim (Eventually.of_forall fun n => by
      rw [split_levelCost]
      exact ENNReal.tsum_le_tsum fun p => hdom p n)) hbfin
  · have hsum := Measure.restrict_iUnion (μ := hausdorff) firstSection_disjoint hm
    rw [firstSection_union] at hsum
    rw [hsum, show μ = (fun p => hausdorff.restrict (firstSection p)) from
      funext fun p => (hloc p).2.1]

end MillsMeasure
