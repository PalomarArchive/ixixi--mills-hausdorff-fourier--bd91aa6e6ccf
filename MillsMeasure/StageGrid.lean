module

public import MillsMeasure.Centered

/-! The Fourier integral on a dyadic band as a finite sum of integrals
over the new unit cylinders. Each old test is constant on such a cell. -/
@[expose] public noncomputable section
open Real Set MeasureTheory BoundedContinuousFunction Filter
namespace MillsMeasure

variable {S : Set ℝ} {i j l n : ℕ}

theorem label_band {x : ℝ} (hx : 0 < x) : x ∈ band S j ↔ label x⁻¹ j ∈ labels S j := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := mem_iUnion.mp h
    have he : label x⁻¹ j = q.val :=
      (mem_cylinder_iff (inv_pos.mpr hx) q.property.1 _).mp (by simpa [cell] using hq)
    rw [he]
    exact q.property
  · intro h
    apply mem_iUnion.mpr
    refine ⟨⟨_,h⟩,?_⟩
    have he := (mem_cylinder_iff (inv_pos.mpr hx) h.1 j).mpr rfl
    simpa [cell] using he

theorem cell_label (hi : 0 < i) {x : ℝ} (hx : x ∈ cylinder (exponent n) i) :
    0 < x ∧ label x⁻¹ n = i := by
  have ht := (edge_pos _ (show (0:ℝ) < i+1 by positivity)).trans hx.1
  exact ⟨ht,(mem_cylinder_iff (inv_pos.mpr ht) hi n).mp (by simpa using hx)⟩

def blockIntegral (S : Set ℝ) (j n l : ℕ) (ξ : ℝ) :=
  ∫ x in dyadicBand n l, innerProbChar (2*π*ξ) x ∂stage S j

def unitIntegral (j n i : ℕ) (ξ : ℝ) :=
  ∫ x in cylinder (exponent n) i, innerProbChar (2*π*ξ) x ∂background j

def StepLabel (j n : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ A : ℝ, 0 < A → label A j = g (label A n)

theorem step_self (j : ℕ) : StepLabel j j id := fun _ _ => rfl
theorem step_previous (j : ℕ) : StepLabel j (j+1) parent :=
  fun _ h => (parent_label h j).symm

theorem stage_unit {g : ℕ → ℕ} (hg : StepLabel j n g) (hi : 0 < i) (ξ : ℝ) :
    (∫ x in cylinder (exponent n) i, innerProbChar (2*π*ξ) x ∂stage S j) =
      mark S j (g i) * unitIntegral j n i ξ := by
  have ht (x) (hx : x ∈ cylinder (exponent n) i) : x ∈ band S j ↔ g i ∈ labels S j := by
    obtain ⟨hx',he⟩ := cell_label hi hx
    rw [label_band hx',hg _ (inv_pos.mpr hx'),he]
  rw [stage,Measure.restrict_restrict (show MeasurableSet (cylinder (exponent n) i)
    from measurableSet_Ioc)]
  by_cases h : g i ∈ labels S j
  · rw [inter_eq_self_of_subset_left (fun x hx => (ht x hx).mpr h)]
    simp [mark,h,unitIntegral]
  · rw [mark_eq_zero h,zero_mul]
    have he : cylinder (exponent n) i ∩ band S j = ∅ :=
      eq_empty_of_forall_notMem fun x hx => h ((ht x hx.1).mp hx.2)
    simp [he]

theorem band_grid (j n l : ℕ) (S : Set ℝ) :
    dyadicBand n l =ᵐ[stage S j]
      ⋃ i ∈ Finset.Ico (2^l:ℕ) (2*2^l), cylinder (exponent n) i := by
  filter_upwards [stage_ae S j] with x hx
  obtain ⟨q,hq⟩ := mem_iUnion.mp hx
  have hx' := (cell_label q.property.1 hq).1
  have hx₀ := inv_pos.mpr hx'
  have hp : 0 < (2:ℕ)^l := by positivity
  have he : x ∈ dyadicBand n l ↔ label x⁻¹ n ∈ Finset.Ico (2^l:ℕ) (2*2^l) := by
    simp only [dyadicBand,mem_preimage,mem_Ico,Finset.mem_Ico,label,
      Nat.le_floor_iff (by positivity : 0 ≤ x⁻¹ ^ exponent n),
      Nat.floor_lt (by positivity : 0 ≤ x⁻¹ ^ exponent n),Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_mul,pow_succ']
  apply propext
  rw [he,mem_iUnion₂]
  constructor
  · intro h
    have ht := hp.trans_le (Finset.mem_Ico.mp h).1
    exact ⟨_,h,by simpa using (mem_cylinder_iff hx₀ ht n).mpr rfl⟩
  · rintro ⟨i,hi,hc⟩
    rw [(cell_label (hp.trans_le (Finset.mem_Ico.mp hi).1) hc).2]
    exact hi

theorem block_grid {g : ℕ → ℕ} (hg : StepLabel j n g) (hs : SchoenfeldInput)
    (h : S ⊆ K) (l : ℕ) (ξ : ℝ) :
    blockIntegral S j n l ξ = ∑ i ∈ Finset.Ico (2^l:ℕ) (2*2^l),
      mark S j (g i) * unitIntegral j n i ξ := by
  have := stage_finite hs h j
  have hint := (innerProbChar (2*π*ξ)).integrable (stage S j)
  have ht (i) (hi : i ∈ Finset.Ico (2^l:ℕ) (2*2^l)) : 0 < i :=
    lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hi).1
  rw [blockIntegral,Measure.restrict_congr_set (band_grid j n l S),
    integral_biUnion_finset (s := fun i : ℕ => cylinder (exponent n) i) _ (fun _ _ => measurableSet_Ioc)
      (fun i hi k hk hik => cylinder_disjoint (ht _ hi) (ht _ hk) hik n)
      (fun _ _ => hint.integrableOn)]
  exact Finset.sum_congr rfl fun i hi => stage_unit hg (ht i hi) ξ

end MillsMeasure
