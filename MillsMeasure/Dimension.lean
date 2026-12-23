module

public import MillsMeasure.FourierStages
public import Mathlib.MeasureTheory.Measure.Support

/-! Fourier dimension uses probability measures whose topological support
lies in the given set. For the nonclosed set K we use a compact section. -/
@[expose] public noncomputable section
open Real Set MeasureTheory
open scoped Topology ENNReal Pointwise
namespace MillsMeasure

def fourierExponents (S : Set ℝ) : Set ℝ :=
  {s ∈ Icc (0:ℝ) 1 | ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ S ∧ Decay μ (s/2)}

def fourierDimension (S : Set ℝ) := sSup (fourierExponents S)

theorem normalize_decay {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ} (hc : IsClosed S)
    (hs : ∀ᵐ x ∂μ, x ∈ S) (hp : 0 < μ univ) {α : ℝ} (hd : Decay μ α) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν.support ⊆ S ∧ Decay ν α := by
  let c := (μ univ)⁻¹
  have ht := measure_ne_top μ univ
  have hc0 : 0 < c.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ht)
    (ENNReal.inv_ne_top.mpr hp.ne')
  refine ⟨c • μ, ⟨?_⟩, Measure.support_subset_of_isClosed hc ?_, ?_⟩
  · rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp.ne' ht
  · change ∀ᵐ x ∂(c • μ), x ∈ S
    rw [ae_iff,Measure.smul_apply,ae_iff.mp hs,smul_zero]
  · obtain ⟨C,hC,h⟩ := hd
    refine ⟨c.toReal * C, mul_pos hc0 hC, fun ξ => ?_⟩
    have he : transform (c • μ) ξ = c.toReal • transform μ ξ := by
      rw [transform_charFun,transform_charFun,charFun_apply_real,charFun_apply_real,
        integral_smul_measure]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hc0,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h ξ) hc0.le

theorem sums_subset {S T : Set ℝ} (hst : S ⊆ T) (n : ℕ) : sums S n ⊆ sums T n := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [sums,sums]
    exact Set.add_subset_add ih hst

theorem compact_part {S : Set ℝ} (h : Admissible S) :
    ∃ j p : ℕ, p ∈ labels K j ∧ prefixSet j p ⊆ S := by
  rcases h with rfl | ⟨j,p,hp,rfl⟩
  · obtain ⟨A,hA⟩ := W₃_nonempty
    exact ⟨0,_,label_mem hA 0,inter_subset_left⟩
  · exact ⟨j,p,hp,Subset.rfl⟩

theorem dimension_of_section_decay (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    (hd : ∀ j p : ℕ, p ∈ labels K j → prefixSet j p ⊆ S → ∀ α : ℝ,
      0 < α → α < 1/37 → Decay (hausdorff.restrict (prefixSet j p)) α) :
    2/37 ≤ fourierDimension S := by
  obtain ⟨j,p,hp,hsub⟩ := compact_part h
  obtain ⟨hpos,hfin⟩ := (exact_prefix_of_input hs hp).1
  have hμ : IsFiniteMeasure (hausdorff.restrict (prefixSet j p)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hc : IsCompact (prefixSet j p) := compact_cylinder j hp.1
  by_contra! hlt
  obtain ⟨s,hlo,hhi⟩ := exists_between (max_lt hlt (show (0:ℝ) < 2/37 by norm_num))
  have hs0 := (max_lt_iff.mp hlo).2
  obtain ⟨ν,hν,ht,hdec⟩ := normalize_decay hc.isClosed
    (ae_restrict_mem hc.measurableSet) (by rw [Measure.restrict_apply_univ]; exact hpos)
    (hd j p hp hsub (s/2) (by linarith) (by linarith))
  have he : s ∈ fourierExponents S :=
    ⟨⟨hs0.le,by linarith⟩,ν,hν,ht.trans hsub,hdec⟩
  exact (max_lt_iff.mp hlo).1.not_ge
    (le_csSup (show BddAbove (fourierExponents S) from ⟨1,fun _ hx => hx.1.2⟩) he)

theorem interval_of_section_decay (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    {α : ℝ} {n : ℕ} (hn : 1 < α * n)
    (hd : ∀ j p : ℕ, p ∈ labels K j → prefixSet j p ⊆ S →
      Decay (hausdorff.restrict (prefixSet j p)) α) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S n := by
  obtain ⟨j,p,hp,hsub⟩ := compact_part h
  obtain ⟨hm,hf⟩ := (exact_prefix_of_input hs hp).1
  obtain ⟨a,b,hab,hi⟩ := section_interval j hp.1 hm hf (hd j p hp hsub) hn
  exact ⟨a,b,hab,hi.trans (sums_subset hsub n)⟩

end MillsMeasure
