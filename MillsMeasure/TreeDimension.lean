module

public import MillsMeasure.TreeHolder
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Full Hausdorff dimension after prescribing any label of a prime tree. -/
@[expose] public noncomputable section
open Real Set MillsRigidity
open scoped NNReal ENNReal

namespace MillsMeasure
namespace TreeCodes

variable {c : ℝ} (T : PrimeTree c) (p : T.labels) (hc : 1 < c)

/-- A Hölder surjection from the coded paths onto the parameter interval. -/
theorem decoder {r : ℝ≥0} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ (f : ℝ → ℝ) (K : ℝ≥0), HolderOnWith K r f (range (point T p hc)) ∧
      Ico (0:ℝ) 1 ⊆ f '' range (point T p hc) := by
  have hr' : 0 < (r:ℝ) := hr
  have hr₁' : (r:ℝ) < 1 := hr₁
  obtain ⟨K,hK,hbound⟩ := inverse_bound T p hc hr' hr₁'
  have hi : Function.Injective (point T p hc) := by
    intro u v e
    have h := hbound u v
    rw [e,sub_self,abs_zero,Real.zero_rpow hr'.ne',mul_zero] at h
    exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h))
  let f : ℝ → ℝ := Function.extend (point T p hc) Subtype.val (fun _ => 0)
  have hf (u : UnitDigit) : f (point T p hc u) = (u:ℝ) := hi.extend_apply _ _ u
  refine ⟨f,⟨K,hK.le⟩,?_,?_⟩
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [hf,hf,edist_dist,edist_dist,Real.dist_eq,Real.dist_eq]
    have h := ENNReal.ofReal_le_ofReal (hbound u v)
    rw [ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr'.le] at h
    exact h.trans_eq (congrArg (· * _) (ENNReal.ofReal_coe_nnreal (p := ⟨K,hK.le⟩)))
  · intro u hu
    exact ⟨point T p hc ⟨u,hu⟩, mem_range_self _, hf ⟨u,hu⟩⟩

theorem coded_dim : dimH (range (point T p hc)) = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  rcases eq_or_lt_of_le (show 0 ≤ r from bot_le) with e|hr₀
  · rw [← e,ENNReal.coe_zero]
    exact bot_le
  have hr₁ : r < 1 := by exact_mod_cast hr
  obtain ⟨f,K,hf,hsub⟩ := decoder T p hc hr₀ hr₁
  have hdim : dimH (Ico (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds
      (Ico_mem_nhds (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)),
      Module.finrank_self, Nat.cast_one]
  have h := (dimH_mono hsub).trans (hf.dimH_image_le hr₀)
  rw [hdim, ENNReal.le_div_iff_mul_le
    (.inl (ENNReal.coe_ne_zero.mpr hr₀.ne')) (.inl ENNReal.coe_ne_top), one_mul] at h
  exact h

end TreeCodes

/-- Each allowed first prime supports a full-dimensional set of Mills numbers. -/
theorem firstPrimeSection_dim {c : ℝ} (hc : 1 < c) (T : PrimeTree c) {p : ℕ}
    (hp : p ∈ T.labels) : dimH (firstPrimeSection c p) = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  rw [← TreeCodes.coded_dim T ⟨p,hp⟩ hc]
  exact dimH_mono (range_subset_iff.mpr (TreeCodes.point_mem T ⟨p,hp⟩ hc))

end MillsMeasure
