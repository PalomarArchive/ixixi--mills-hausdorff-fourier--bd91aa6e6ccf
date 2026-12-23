module

public import MillsMeasure.Inversion
public import MillsMeasure.Identification
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Repeated sums, with repetitions allowed. The decay is an explicit input. -/
@[expose] public noncomputable section
open MeasureTheory Real Set
open scoped Pointwise ENNReal
namespace MillsMeasure

def sums (S : Set ℝ) : ℕ → Set ℝ
  | 0 => {0}
  | n+1 => sums S n + S

def Decay (μ : Measure ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖transform μ ξ‖ ≤ C * (1 + |ξ|) ^ (-α)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {S : Set ℝ}

theorem compact_sums (hS : IsCompact S) (n : ℕ) : IsCompact (sums S n) := by
  induction n with
  | zero => exact isCompact_singleton
  | succ n ih => exact ih.add hS

theorem exists_convolution (hS : IsCompact S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hp : 0 < μ univ) (n : ℕ) :
    ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ 0 < ν univ ∧ (∀ᵐ x ∂ν, x ∈ sums S n) ∧
      ∀ ξ, transform ν ξ = transform μ ξ ^ n := by
  induction n with
  | zero =>
    refine ⟨Measure.dirac 0, inferInstance, by simp, ?_, ?_⟩
    · exact (ae_dirac_iff (compact_sums hS 0).measurableSet).mpr rfl
    · intro ξ
      simp [transform_charFun, charFun_dirac]
  | succ n ih =>
    obtain ⟨ν, hν, hpν, hsν, htν⟩ := ih
    refine ⟨ν ∗ μ, inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod]
      exact ENNReal.mul_pos hpν.ne' hp.ne'
    · unfold Measure.conv
      apply (ae_map_iff measurable_add.aemeasurable (compact_sums hS (n+1)).measurableSet).mpr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsν,
        Measure.quasiMeasurePreserving_snd.ae hs] with x h₁ h₂
      exact Set.mem_add.mpr ⟨_, h₁, _, h₂, rfl⟩
    · intro ξ
      rw [pow_succ, ← htν, transform_charFun, charFun_conv, transform_charFun, transform_charFun]

theorem Decay.integrable_pow {α : ℝ} (h : Decay μ α) {n : ℕ} (hn : 1 < α * n) :
    Integrable (fun ξ => transform μ ξ ^ n) := by
  obtain ⟨C, -, hC⟩ := h
  have hi : Integrable (fun ξ : ℝ => (1 + ‖ξ‖) ^ (-(α * n))) :=
    integrable_one_add_norm (by simpa using hn)
  refine (hi.const_mul (C ^ n)).mono' ((continuous_transform μ).pow n).aestronglyMeasurable
    (ae_of_all _ fun ξ => ?_)
  rw [norm_pow, Real.norm_eq_abs, ← neg_mul, rpow_mul_natCast (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC ξ) n

theorem interval_of_decay {α : ℝ} {n : ℕ} (hS : IsCompact S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hp : 0 < μ univ) (h : Decay μ α) (hn : 1 < α * n) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S n := by
  obtain ⟨ν, hν, hpν, hsν, htν⟩ := exists_convolution hS hs hp n
  apply interval_of_integrable_transform (compact_sums hS n).isClosed hsν hpν
  rw [funext htν]
  exact h.integrable_pow hn

theorem interval_39 (hS : IsCompact S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hp : 0 < μ univ) (h : Decay μ (1/38)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S 39 :=
  interval_of_decay hS hs hp h (by norm_num)

theorem interval_38 (hS : IsCompact S) (hs : ∀ᵐ x ∂μ, x ∈ S)
    (hp : 0 < μ univ) (h : Decay μ (2/75)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S 38 :=
  interval_of_decay hS hs hp h (by norm_num)

theorem threshold_38 : (1 / 38 : ℝ) * 38 = 1 := by norm_num

/-- Decay must hold for this particular restriction. -/
theorem section_interval {α : ℝ} {k : ℕ} (n : ℕ) {p : ℕ} (hp : 0 < p)
    (hm : 0 < hausdorff (K ∩ cylinder (exponent n) p))
    (hf : hausdorff (K ∩ cylinder (exponent n) p) < ∞)
    (hd : Decay (hausdorff.restrict (K ∩ cylinder (exponent n) p)) α) (hk : 1 < α * k) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums (K ∩ cylinder (exponent n) p) k := by
  have hc := compact_cylinder n hp
  have : IsFiniteMeasure (hausdorff.restrict (K ∩ cylinder (exponent n) p)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  exact interval_of_decay hc (ae_restrict_mem hc.measurableSet)
    (by rwa [Measure.restrict_apply_univ]) hd hk

theorem section_interval_38 (n : ℕ) {p : ℕ} (hp : 0 < p)
    (hm : 0 < hausdorff (K ∩ cylinder (exponent n) p))
    (hf : hausdorff (K ∩ cylinder (exponent n) p) < ∞)
    (hd : Decay (hausdorff.restrict (K ∩ cylinder (exponent n) p)) (2/75)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums (K ∩ cylinder (exponent n) p) 38 :=
  section_interval n hp hm hf hd (by norm_num)

end MillsMeasure
