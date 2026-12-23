module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! An integrable Fourier transform forces every closed carrier of a nonzero
finite measure on the line to contain an open interval. -/
@[expose] public noncomputable section
open Real Set MeasureTheory FourierTransform VectorFourier
open scoped RealInnerProductSpace Topology
namespace MillsMeasure

/-- The sign and factor of 2π are those of the analytic Fourier transform. -/
def transform (μ : Measure ℝ) : ℝ → ℂ :=
  fourierIntegral fourierChar μ (innerₗ ℝ) (1 : ℝ → ℂ)

theorem transform_charFun (μ : Measure ℝ) (ξ : ℝ) :
    transform μ ξ = charFun μ (-(2 * π) * ξ) := by
  rw [charFun_eq_fourierIntegral', smul_eq_mul, ← mul_assoc, neg_mul_neg,
    inv_mul_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
  rfl

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem continuous_transform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Continuous (transform μ) :=
  fourierIntegral_continuous continuous_fourierChar continuous_inner (integrable_const _)

private theorem flip_inner : (innerₗ ℝ).flip = innerₗ ℝ := by
  ext
  rfl

private theorem flip_neg_inner : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
  ext
  rfl

/-- Duality with Schwartz tests gives the inverse transform on the support. -/
theorem integrate_test (h : Integrable (transform μ)) (φ : SchwartzMap ℝ ℂ) :
    (∫ x, φ x * 𝓕⁻ (transform μ) x) = ∫ x, φ x ∂μ := by
  have hφ : Integrable (𝓕⁻ (φ : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ φ).integrable
  have h₁ := integral_fourierIntegral_smul_eq_flip (L := -innerₗ ℝ)
    continuous_fourierChar continuous_inner.neg (φ.integrable (μ := volume)) h
  rw [flip_neg_inner] at h₁
  have h₂ := integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner (integrable_const (μ := μ) (1 : ℂ)) hφ
  rw [flip_inner] at h₂
  calc
    _ = ∫ ξ, 𝓕⁻ (φ : ℝ → ℂ) ξ * transform μ ξ := h₁.symm
    _ = ∫ ξ, transform μ ξ * 𝓕⁻ (φ : ℝ → ℂ) ξ := by simp_rw [mul_comm]
    _ = ∫ x, (1 : ℂ) * 𝓕 (𝓕⁻ (φ : ℝ → ℂ)) x ∂μ := h₂
    _ = _ := by simp only [one_mul, ← SchwartzMap.fourierInv_coe,
      ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

theorem interval_of_integrable_transform {S : Set ℝ} (hS : IsClosed S)
    (hs : ∀ᵐ x ∂μ, x ∈ S) (hpos : 0 < μ univ) (h : Integrable (transform μ)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ S := by
  let f := 𝓕⁻ (transform μ)
  have hf : Continuous f :=
    fourierIntegral_continuous (L := -innerₗ ℝ) continuous_fourierChar continuous_inner.neg h
  have ha : ∀ᵐ x ∂volume, x ∈ Sᶜ → f x = 0 := by
    apply hS.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrable.locallyIntegrableOn _)
    intro g hg hgc ht
    have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    let φ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
    simp_rw [Complex.real_smul]
    change (∫ x, φ x * 𝓕⁻ (transform μ) x) = 0
    rw [integrate_test h φ]
    apply integral_eq_zero_of_ae
    filter_upwards [hs] with x hx
    have hz : g x = 0 := by
      by_contra hne
      exact (ht (subset_tsupport g hne)) hx
    change Complex.ofRealCLM (g x) = 0
    rw [hz, map_zero]
  have hzero : EqOn f 0 Sᶜ := by
    apply Measure.eqOn_of_ae_eq ((ae_restrict_iff' hS.isOpen_compl.measurableSet).mpr ha)
      hf.continuousOn continuous_const.continuousOn
    rw [hS.isOpen_compl.interior_eq]
    exact subset_closure
  have hne : ∃ x, f x ≠ 0 := by
    by_contra! hz
    have he : 𝓕⁻ (transform μ) = 0 := funext hz
    have hi : Integrable (𝓕 (transform μ)) := by
      have hz' : 𝓕 (transform μ) = 0 := by
        ext x
        simpa using (Real.fourierInv_eq_fourier_neg (transform μ) (-x)).symm.trans
          (congrFun he (-x))
      rw [hz']
      exact integrable_zero _ _ _
    have ht := h.fourier_fourierInv_eq hi ((continuous_transform μ).continuousAt (x := 0))
    have hp : 0 < μ.real univ := ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    rw [he, transform_charFun, mul_zero, charFun_zero] at ht
    apply (Complex.ofReal_ne_zero.mpr hp.ne')
    simpa [Real.fourier_eq] using ht.symm
  obtain ⟨x, hx⟩ := hne
  have hn : S ∈ 𝓝 x := by
    filter_upwards [hf.continuousAt.eventually_ne hx] with y hy
    exact by_contra fun hy' => hy (hzero hy')
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  exact ⟨a, b, hab.1.trans hab.2, hsub⟩

end MillsMeasure
