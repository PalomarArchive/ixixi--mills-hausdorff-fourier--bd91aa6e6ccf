module

public import MillsMeasure.Exact

/-! The finite-stage densities of the paper. The measure is restricted
to the union of the cylinders that actually meet the specified set. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory Set
open scoped ENNReal Topology
namespace MillsMeasure

def band (S : Set ℝ) (n : ℕ) : Set ℝ := ⋃ q, cell S n q

def stageDensity (n : ℕ) (x : ℝ) := R ((exponent n : ℝ) * log x⁻¹)

def background (n : ℕ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (stageDensity n x))

def stage (S : Set ℝ) (n : ℕ) : Measure ℝ := (background n).restrict (band S n)

theorem measurable_band (S : Set ℝ) (n : ℕ) : MeasurableSet (band S n) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc

theorem stage_ae (S : Set ℝ) (n : ℕ) : ∀ᵐ x ∂stage S n, x ∈ band S n :=
  ae_restrict_mem (measurable_band S n)

theorem stage_cell {S : Set ℝ} {n : ℕ} (q : labels S n) :
    stage S n (cell S n q) = background n (cell S n q) := by
  rw [stage, Measure.restrict_apply (show MeasurableSet (cell S n q) from measurableSet_Ioc),
    inter_eq_self_of_subset_left (show cell S n q ⊆ band S n from subset_iUnion _ q)]

theorem background_eval (n p : ℕ) : background n (cylinder (exponent n) p) =
    ∫⁻ x in cylinder (exponent n) p, ENNReal.ofReal (stageDensity n x) ∂volume :=
  withDensity_apply _ measurableSet_Ioc

theorem physical_length {p : ℕ} (_hp : 0 < p) (n : ℕ) :
    volume (cylinder (exponent n) p) = ENNReal.ofReal (width (exponent n) p) :=
  Real.volume_Ioc

theorem density_domain {n p : ℕ} (hp : 0 < p) {x : ℝ} (hx : x ∈ cylinder (exponent n) p) :
    log p ≤ (exponent n : ℝ) * log x⁻¹ ∧ (exponent n : ℝ) * log x⁻¹ ≤ log ((p:ℝ)+1) := by
  have hx0 := (edge_pos _ (show (0:ℝ) < p + 1 by positivity)).trans hx.1
  have hi := inv_pos.mpr hx0
  have he := (mem_cylinder_iff hi hp n).mp (by simpa using hx)
  have hpow := pow_pos hi (exponent n)
  obtain ⟨hl,hu⟩ := (Nat.floor_eq_iff hpow.le).mp he
  rw [← log_pow]
  exact ⟨log_le_log (by exact_mod_cast hp) hl,log_le_log hpow hu.le⟩

theorem stageDensity_bounds {p n : ℕ} (hp : 1 < (p:ℝ)) (hl : 1 ≤ log p)
    (hr : (p:ℝ)+1 ≤ p * (1+err p)) {x : ℝ} (hx : x ∈ cylinder (exponent n) p) :
    R (log p) ≤ stageDensity n x ∧ stageDensity n x ≤ (1+err p) * R (log p) := by
  have hp0 := one_pos.trans hp
  have h := density_domain (by exact_mod_cast hp0) hx
  have hR := R_pos (log_pos hp)
  exact ⟨R_mono hl h.1, (R_mono (hl.trans h.1) h.2).trans
    ((R_log_le hp0 hl (lt_add_one _).le).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp0).mpr (by linarith)) hR.le))⟩

theorem background_bounds {p : ℕ} (hp : 1 < (p:ℝ)) (hl : 1 ≤ log p)
    (hr : (p:ℝ)+1 ≤ p * (1+err p)) (n : ℕ) :
    ENNReal.ofReal (weight (exponent n) p) ≤ background n (cylinder (exponent n) p) ∧
    background n (cylinder (exponent n) p) ≤
      ENNReal.ofReal ((1+err p) * weight (exponent n) p) := by
  have hp0 := one_pos.trans hp
  have hp' : 0 < p := by exact_mod_cast hp0
  have hw := width_pos (one_pos.trans_le (exp_ge_one n)) hp0
  have hs := R_pos (log_pos hp)
  have hc : MeasurableSet (cylinder (exponent n) p) := measurableSet_Ioc
  have he := err_nonneg p
  rw [background_eval, weight, mul_comm (width (exponent n) p), ← mul_assoc,
    ENNReal.ofReal_mul hs.le, ENNReal.ofReal_mul (by positivity), ← physical_length hp' n,
    ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · exact setLIntegral_mono' hc fun x hx => ENNReal.ofReal_le_ofReal
      (stageDensity_bounds hp hl hr hx).1
  · exact setLIntegral_mono' hc fun x hx => ENNReal.ofReal_le_ofReal
      (stageDensity_bounds hp hl hr hx).2

theorem background_finite {p : ℕ} (hp : 1 < (p:ℝ)) (n : ℕ) :
    background n (cylinder (exponent n) p) < ∞ := by
  have hp0 := one_pos.trans hp
  have hp' : 0 < p := by exact_mod_cast hp0
  have hc : ContinuousOn R (Icc (log p) (log ((p:ℝ)+1))) := by
    intro x hx
    have hx0 := (log_pos hp).trans_le hx.1
    unfold R
    fun_prop (disch := positivity)
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  rw [background_eval]
  have hle : (∫⁻ x in cylinder (exponent n) p, ENNReal.ofReal (stageDensity n x)) ≤
      ∫⁻ _ in cylinder (exponent n) p, ENNReal.ofReal M := by
    apply setLIntegral_mono' (show MeasurableSet (cylinder (exponent n) p) from measurableSet_Ioc)
    intro x hx
    exact ENNReal.ofReal_le_ofReal (hM ⟨_,density_domain hp' hx,rfl⟩)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, physical_length hp' n]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

end MillsMeasure
