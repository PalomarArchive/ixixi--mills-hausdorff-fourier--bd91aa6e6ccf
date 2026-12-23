module

public import MillsMeasure.StageBounds

/-! Weak convergence for the varying densities, including the countable
union over first labels. Compare integrals on the disjoint cells with
a common bound for the oscillation of the test function. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace MillsMeasure

variable {S : Set ℝ} {n : ℕ} {μ ν : Measure ℝ} {c ε : ℝ≥0∞}

theorem band_integral (h : ∀ᵐ x ∂μ, x ∈ band S n) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) = ∑' q : labels S n, ∫⁻ x in cell S n q, f x ∂μ := by
  have ht := lintegral_iUnion (μ := μ) (fun _ => measurableSet_Ioc) (cells_disjoint S n) f
  exact (show (∫⁻ x, f x ∂μ) = ∫⁻ x in band S n, f x ∂μ by
    rw [Measure.restrict_eq_self_of_ae_mem h]).trans ht

theorem band_mass (h : ∀ᵐ x ∂μ, x ∈ band S n) :
    μ univ = ∑' q : labels S n, μ (cell S n q) := by
  rw [← measure_iUnion (cells_disjoint _ _) (fun _ => measurableSet_Ioc)]
  exact le_antisymm (measure_mono_ae (h.mono fun _ hx _ => hx)) (measure_mono (subset_univ _))

theorem band_compare (hμ : ∀ᵐ x ∂μ, x ∈ band S n) (hν : ∀ᵐ x ∂ν, x ∈ band S n)
    (h : ∀ q : labels S n, μ (cell S n q) ≤ c * ν (cell S n q))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (ho : ∀ q : labels S n, ∀ x ∈ cell S n q, ∀ y ∈ cell S n q, f x ≤ f y + ε) :
    (∫⁻ x, f x ∂μ) ≤ c * ((∫⁻ x, f x ∂ν) + ε * ν univ) := by
  rw [← lintegral_const, ← lintegral_add_left hf, band_integral hμ, band_integral hν,
    ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro q
  let r := sSup (f '' cell S n q)
  have hc : MeasurableSet (cell S n q) := measurableSet_Ioc
  have hf₁ (x) (hx : x ∈ cell S n q) : f x ≤ r := le_sSup (mem_image_of_mem f hx)
  have hf₂ (y) (hy : y ∈ cell S n q) : r ≤ f y + ε := by
    apply sSup_le
    rintro _ ⟨x,hx,rfl⟩
    exact ho q x hx y hy
  calc
    _ ≤ ∫⁻ _ in cell S n q, r ∂μ := setLIntegral_mono' hc hf₁
    _ ≤ c * (∫⁻ _ in cell S n q, r ∂ν) := by
      rw [setLIntegral_const,setLIntegral_const,mul_left_comm]
      exact mul_le_mul_right (h q) _
    _ ≤ _ := mul_le_mul_right (setLIntegral_mono' hc hf₂) _

theorem cell_in_unit (q : labels S n) : cell S n q ⊆ Icc (0:ℝ) 1 := by
  have hp : (1:ℝ) ≤ q.val := by exact_mod_cast q.property.1
  have hm := one_pos.trans_le (exp_ge_one n)
  intro x hx
  exact ⟨(edge_pos _ (by positivity)).le.trans hx.1.le,
    hx.2.trans (rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr (by positivity)))⟩

theorem cell_oscillation (S : Set ℝ) (f : ℝ →ᵇ ℝ≥0) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ q : labels S n, ∀ x ∈ cell S n q, ∀ y ∈ cell S n q,
      (f x : ℝ≥0∞) ≤ f y + ENNReal.ofReal e := by
  have hc := (isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    f.continuous.continuousOn
  obtain ⟨δ,hδ,hf⟩ := uniformContinuousOn_iff.mp hc e he
  filter_upwards [mesh_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn q x hx y hy
  have hxy := (edist_le_ediam_of_mem hx hy).trans_lt ((cell_mesh S n q).trans_lt hn)
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hxy
  have h := hf x (cell_in_unit q hx) y (cell_in_unit q hy) hxy
  rw [NNReal.dist_eq] at h
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg _) he.le]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self ((f x : ℝ) - f y)])

private theorem buffers {x y B : ℝ≥0∞} (h : x < y) (hb : B ≠ ∞) :
    ∃ c e : ℝ, 1 < c ∧ 0 < e ∧ ENNReal.ofReal c * (x + ENNReal.ofReal e * B) < y := by
  have h₀ : Tendsto (fun e : ℝ => ENNReal.ofReal e) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id))
  have h₁ : Tendsto (fun e : ℝ => ENNReal.ofReal (1 + e)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) (show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id)).const_add 1)
  have ht := ENNReal.Tendsto.mul h₁ (Or.inl one_ne_zero)
    (tendsto_const_nhds (x := x) |>.add (ENNReal.Tendsto.mul_const (b := B) h₀ (Or.inr hb)))
    (Or.inr ENNReal.one_ne_top)
  simp only [zero_mul,add_zero,one_mul] at ht
  obtain ⟨e,he,he'⟩ := ((show ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e from self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds h))).exists
  exact ⟨1+e,e,by linarith,he,he'⟩

theorem Admissible.ae_band (h : Admissible S) (n : ℕ) :
    ∀ᵐ x ∂hausdorff.restrict S, x ∈ band S n :=
  (ae_restrict_mem h.measurableSet).mono fun _ hx => cells_cover h.subset n hx

theorem Admissible.stage_tendsto (h : Admissible S) (hs : SchoenfeldInput)
    (f : ℝ →ᵇ ℝ≥0) :
    Tendsto (fun n => ∫⁻ x, f x ∂stage S n) atTop (𝓝 (∫⁻ x, f x ∂hausdorff.restrict S)) := by
  let M := hausdorff.restrict S
  have hf : Measurable (fun x => (f x : ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
  have hm : M univ < ∞ := by
    unfold M
    rw [Measure.restrict_apply_univ]
    exact (measure_mono h.subset).trans_lt (exact_gauge_of_input hs).1.2
  have hb : ∀ᶠ n : ℕ in atTop, stage S n univ ≤ ENNReal.ofReal 2 * M univ := by
    filter_upwards [h.stage_ratio hs (show (1:ℝ) < 2 by norm_num)] with n hn
    unfold M
    rw [band_mass (stage_ae S n), band_mass (h.ae_band n), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun q => (hn q).1
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · obtain ⟨c,e,hc,he,hlt⟩ := buffers ha (ENNReal.mul_lt_top
      (show ENNReal.ofReal 2 < ∞ from ENNReal.ofReal_lt_top) hm).ne
    filter_upwards [hb,h.stage_ratio hs hc,cell_oscillation S f he] with n hB hn ho
    by_contra! hle
    exact hlt.not_ge ((band_compare (h.ae_band n) (stage_ae S n)
      (fun q => (hn q).2) hf ho).trans (by gcongr))
  · obtain ⟨c,e,hc,he,hlt⟩ := buffers hb' hm.ne
    filter_upwards [h.stage_ratio hs hc,cell_oscillation S f he] with n hn ho
    exact (band_compare (stage_ae S n) (h.ae_band n) (fun q => (hn q).1) hf ho).trans_lt hlt

def finiteStage (hs : SchoenfeldInput) (h : Admissible S) (n : ℕ) : FiniteMeasure ℝ :=
  ⟨stage S n, stage_finite hs h.subset n⟩

theorem weak_of_input (hs : SchoenfeldInput) (h : Admissible S) :
    ∃ μ : FiniteMeasure ℝ, (μ : Measure ℝ) = hausdorff.restrict S ∧
      Tendsto (finiteStage hs h) atTop (𝓝 μ) := by
  have hm : IsFiniteMeasure (hausdorff.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (measure_mono h.subset).trans_lt (exact_gauge_of_input hs).1.2
  refine ⟨(⟨hausdorff.restrict S,hm⟩ : FiniteMeasure ℝ),rfl,FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mpr ?_⟩
  exact fun f => h.stage_tendsto hs f

end MillsMeasure
