module

public import MillsMeasure.Sumset
public import MillsMeasure.Parts

/-! A dyadic mean square bound. Fourier duality turns the frequency interval
into a kernel on the difference measure. Each doubling costs only the mass
within half an inverse scale of the origin. -/
@[expose] public noncomputable section
open Real Set MeasureTheory VectorFourier Filter
open scoped ENNReal RealInnerProductSpace Pointwise
namespace MillsMeasure

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem window_bound {U : ℝ} (hU : 0 < U) (x : ℝ) :
    |x| * ‖transform (volume.restrict (Icc (-U) U)) x‖ ≤ 2 := by
  have hab : -U ≤ U := by linarith
  have h := decreasing_parts hab (f := fun _ => 1) (f' := fun _ => 0)
    (fun t _ => hasDerivAt_const t 1) continuousOn_const (fun _ _ => le_rfl)
    (fun _ _ => zero_le_one) (-x)
  simp only [Complex.ofReal_one, one_mul, mul_one, abs_neg,
    intervalIntegral.integral_of_le hab] at h
  rw [transform_charFun, charFun_apply_real, integral_Icc_eq_integral_Ioc]
  convert h using 3
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  unfold wave
  push_cast
  ring_nf

private theorem duality (μ : Measure ℝ) [IsFiniteMeasure μ] (U : ℝ) :
    (↑(∫ ξ in Icc (-U) U, ‖transform μ ξ‖ ^ 2) : ℂ) =
      ∫ x, transform (volume.restrict (Icc (-U) U)) x ∂(μ ∗ μ.map ((-1 : ℝ) * ·)) := by
  let ν := μ ∗ μ.map ((-1 : ℝ) * ·)
  let ρ := volume.restrict (Icc (-U) U)
  have he (ξ : ℝ) : transform ν ξ = (↑(‖transform μ ξ‖ ^ 2) : ℂ) := by
    rw [transform_charFun, transform_charFun, charFun_conv, charFun_map_mul, neg_one_mul,
      charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht := integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner (integrable_const (μ := ν) (1 : ℂ))
    (integrable_const (μ := ρ) (1 : ℂ))
  have flip : (innerₗ ℝ).flip = innerₗ ℝ := by ext; rfl
  simp only [flip, smul_eq_mul, mul_one, one_mul] at ht
  rw [← integral_complex_ofReal]
  simp_rw [← he]
  exact ht

private theorem conv_mass (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b B : ℝ} (h : ∀ x : ℝ, μ.real (Icc (a-x) (b-x)) ≤ B) :
    (μ ∗ ν).real (Icc a b) ≤ B * ν.real univ := by
  have hn := measureReal_nonneg.trans (h 0)
  unfold Measure.real
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Icc,
    Measure.prod_apply_symm (measurable_add measurableSet_Icc)]
  have hb : (∫⁻ y, μ ((fun x => (x,y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc a b)) ∂ν)
      ≤ ∫⁻ _ : ℝ, ENNReal.ofReal B ∂ν := by
    apply lintegral_mono
    intro y
    have he : (fun x => (x,y)) ⁻¹' ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc a b)
        = Icc (a-y) (b-y) := by
      ext x
      simp only [mem_preimage, mem_Icc, sub_le_iff_le_add, le_sub_iff_add_le]
    dsimp only
    rw [he]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (h y))
  rw [lintegral_const] at hb
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn] using
    ENNReal.toReal_mono (by finiteness) hb

/-- A bound for every integrable function capped at the scale of the window
and bounded away from the origin by the reciprocal distance. -/
private theorem cap_integral {q C D : ℝ} (hq : 1 < q)
    (hm : ∀ k : ℕ, (2:ℝ)^k * ν.real (Icc (-((2:ℝ)^k)⁻¹/2) (((2:ℝ)^k)⁻¹/2)) ≤ C*q^k)
    (hD : 4 * ν.real univ ≤ D) (hC : 8*C ≤ D*(q-1)) (n : ℕ)
    {f : ℝ → ℝ} (hi : Integrable f ν) (h₁ : ∀ x, f x ≤ 4*2^n)
    (h₂ : ∀ x, |x| * f x ≤ 2) :
    ∫ x, f x ∂ν ≤ D*q^n := by
  induction n generalizing f with
  | zero =>
    refine (integral_mono hi (integrable_const _) (show f ≤ fun _ => 4*2^0 from h₁)).trans ?_
    simpa [integral_const, mul_comm] using hD
  | succ n ih =>
    let U := (2:ℝ)^n
    have hu : 0 < U := by unfold U; positivity
    let I := Icc (-U⁻¹/2) (U⁻¹/2)
    let g := I.indicator (fun _ => 8*U)
    have hg : Integrable g ν := (integrable_const _).indicator measurableSet_Icc
    have hg₀ (x) : 0 ≤ g x := indicator_nonneg (fun _ _ => by positivity) x
    have hs (x) : f x - g x ≤ 4*U := by
      by_cases hx : x ∈ I
      · rw [show g x = 8*U from indicator_of_mem hx _]
        have ht := h₁ x
        rw [pow_succ] at ht
        change f x - 8 * 2^n ≤ 4 * 2^n
        linarith only [ht, show (0:ℝ) < 2^n by positivity]
      have hx' : U⁻¹/2 < |x| := by
        by_contra! he
        exact hx ⟨by linarith [(abs_le.mp he).1],(abs_le.mp he).2⟩
      have hx₀ : 0 < |x| := (by positivity : 0 < U⁻¹/2).trans hx'
      have hu' := mul_lt_mul_of_pos_right hx' hu
      rw [div_mul_eq_mul_div, inv_mul_cancel₀ hu.ne'] at hu'
      apply (sub_le_self _ (hg₀ x)).trans
      apply le_of_mul_le_mul_left _ hx₀
      nlinarith [h₂ x]
    have hi' := ih (f := fun x => f x - g x) (hi.sub hg) hs (fun x =>
      (mul_le_mul_of_nonneg_left (sub_le_self _ (hg₀ x)) (abs_nonneg x)).trans (h₂ x))
    rw [integral_sub hi hg] at hi'
    have hb : ∫ x, g x ∂ν ≤ 8*C*q^n := by
      unfold g
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
      change ν.real I * (8*U) ≤ _
      linarith only [show U * ν.real I ≤ C*q^n from hm n]
    have hq' := one_pos.trans hq
    rw [pow_succ]
    linarith only [hi', hb, mul_le_mul_of_nonneg_right hC (show 0 ≤ q^n by positivity)]

/-- A bound on all intervals of length 2⁻ᵏ controls the mean square
of the Fourier transform up to frequency 2ᵏ. -/
theorem fourier_average {q C : ℝ} (hq : 1 < q) (hC : 0 < C)
    (hm : ∀ (k : ℕ) (a b : ℝ), b-a = ((2:ℝ)^k)⁻¹ →
      (2:ℝ)^k * μ.real (Icc a b) ≤ C*q^k) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      ∫ ξ in Icc (-(2:ℝ)^n) (2^n), ‖transform μ ξ‖^2 ≤ D*q^n := by
  let η := μ.map ((-1 : ℝ) * ·)
  let ν := μ ∗ η
  have hm' (k : ℕ) :
      (2:ℝ)^k * ν.real (Icc (-((2:ℝ)^k)⁻¹/2) (((2:ℝ)^k)⁻¹/2)) ≤ (C * η.real univ)*q^k := by
    have hk : 0 < (2:ℝ)^k := by positivity
    have hb := conv_mass μ η (a := -((2:ℝ)^k)⁻¹/2) (b := ((2:ℝ)^k)⁻¹/2)
      (B := C*q^k/2^k) (fun x => (le_div_iff₀' hk).mpr (hm k _ _ (by ring)))
    refine (mul_le_mul_of_nonneg_left hb hk.le).trans_eq ?_
    field_simp
  let D := 1 + 4*ν.real univ + 8*(C * η.real univ)/(q-1)
  have hη : 0 ≤ η.real univ := measureReal_nonneg
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hq' := sub_pos.mpr hq
  have hD : 4*ν.real univ ≤ D := by
    unfold D
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  have hD' : 8*(C * η.real univ) ≤ D*(q-1) :=
    (div_le_iff₀ hq').mp (le_add_of_nonneg_left (by positivity))
  refine ⟨D, by unfold D; positivity, fun n => ?_⟩
  let U := (2:ℝ)^n
  have hu : 0 < U := by unfold U; positivity
  let ρ := volume.restrict (Icc (-U) U)
  have hb (x : ℝ) : ‖transform ρ x‖ ≤ 4*U := by
    rw [transform_charFun]
    refine (norm_charFun_le _).trans ?_
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    linarith
  have hi := Integrable.of_bound (μ := ν) (continuous_transform ρ).aestronglyMeasurable
    (4*U) (ae_of_all _ hb)
  have he := congrArg norm (duality μ U)
  rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at he
  rw [he]
  exact (norm_integral_le_integral_norm _).trans
    (cap_integral hq hm' hD hD' n hi.norm hb (window_bound hu))

/-- Combining mean square growth with strictly faster pointwise decay gives
integrability of the cube, even for arbitrarily small positive decay. -/
theorem Decay.integrable_cube {α ε D : ℝ} (hd : Decay μ α)
    (he : 0 < ε) (ha : ε < α)
    (hm : ∀ n : ℕ, ∫ ξ in Icc (-(2:ℝ)^n) (2^n), ‖transform μ ξ‖^2 ≤ D*(2^ε)^n) :
    Integrable (fun ξ => transform μ ξ ^ 3) := by
  obtain ⟨C,hC,ht⟩ := hd
  let B (k : ℕ) := Icc (-(2:ℝ)^(k+1)) ((2:ℝ)^(k+1))
  let A (k : ℕ) := B k ∩ {ξ : ℝ | (2:ℝ)^k ≤ 1+|ξ|}
  have hu : ⋃ k, A k = univ := by
    refine eq_univ_of_forall fun ξ => ?_
    obtain ⟨k,hl,hr⟩ := exists_nat_pow_near (le_add_of_nonneg_right (abs_nonneg ξ))
      (by norm_num : (1:ℝ) < 2)
    exact mem_iUnion.mpr ⟨k, abs_le.mp (by linarith), hl⟩
  have hi (k) : IntegrableOn (fun ξ => transform μ ξ ^ 3) (A k) :=
    (((continuous_transform μ).pow 3).integrableOn_Icc).mono_set inter_subset_left
  rw [← integrableOn_univ, ← hu]
  apply integrableOn_iUnion_of_summable_integral_norm hi
  have hr : (2:ℝ)^(ε-α) < 1 :=
    rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ha)
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
    (fun k => ?_) ((summable_geometric_of_lt_one (by positivity) hr).mul_left (C*D*2^ε))
  let c := C * ((2:ℝ)^(-α))^k
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : IntegrableOn (fun ξ => ‖transform μ ξ‖ ^ 2) (B k) :=
    ((continuous_transform μ).norm.pow 2).integrableOn_Icc
  have hs : A k ⊆ B k := inter_subset_left
  have hmeas : MeasurableSet (A k) :=
    measurableSet_Icc.inter (measurableSet_le measurable_const (by fun_prop))
  calc
    _ ≤ ∫ ξ in A k, c * ‖transform μ ξ‖ ^ 2 := by
      apply setIntegral_mono_on (Integrable.norm (hi k))
        (Integrable.const_mul (hb.mono_set hs) c) hmeas
      intro ξ hξ
      have hle : ‖transform μ ξ‖ ≤ c := by
        unfold c
        rw [← rpow_mul_natCast (by norm_num), mul_comm (-α), rpow_natCast_mul (by norm_num)]
        exact (ht ξ).trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_nonpos (by positivity) hξ.2 (neg_nonpos.mpr (he.trans ha).le)) hC.le)
      rw [norm_pow, pow_succ', pow_two]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ ≤ c * (D*(2^ε)^(k+1)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hb
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hs)).trans (hm (k+1))) hc
    _ = C*D*2^ε * (2^(ε-α))^k := by
      unfold c
      rw [sub_eq_add_neg, rpow_add (by norm_num : (0:ℝ) < 2), mul_pow, pow_succ]
      ring

end MillsMeasure
