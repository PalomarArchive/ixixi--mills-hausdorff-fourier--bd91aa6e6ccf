module

public import MillsMeasure.Gauge
public import MillsMeasure.Cylinder
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A sharp small-interval bound and a sequence of covers identify the measure.
The constant in the interval bound can be arbitrarily close to one. -/
@[expose] public noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
namespace MillsMeasure

def cost (d : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (gauge d.toReal)

def hausdorff : Measure ℝ := Measure.mkMetric cost

@[simp] theorem cost_zero : cost 0 = 0 := by simp [cost]

theorem cost_cylinder {m p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    cost (ediam (cylinder m p)) = ENNReal.ofReal (gauge (width m p)) := by
  unfold cylinder cost
  rw [Real.ediam_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr
    ((sub_pos.mp (width_pos hm hp)).le))]
  rfl

theorem extension_independent {g : ℝ≥0∞ → ℝ≥0∞} (h : g =ᶠ[𝓝 0] cost) :
    (Measure.mkMetric g : Measure ℝ) = hausdorff :=
  le_antisymm (Measure.mkMetric_mono h.le) (Measure.mkMetric_mono h.symm.le)

/-- Bound on all sufficiently short closed intervals, including points. -/
def SharpBound (μ : Measure ℝ) (g : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ c : ℝ≥0∞, 1 < c → c < ∞ → ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧
    ∀ a b : ℝ, a ≤ b → ENNReal.ofReal (b - a) ≤ δ →
      μ (Icc a b) ≤ c * g (ENNReal.ofReal (b - a))

theorem SharpBound.le {μ : Measure ℝ} {g : ℝ≥0∞ → ℝ≥0∞} (h : SharpBound μ g) :
    μ ≤ Measure.mkMetric g := by
  intro s
  have ht : Tendsto (fun c : ℝ≥0∞ => c) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hlim := ENNReal.Tendsto.mul_const (b := (Measure.mkMetric g : Measure ℝ) s)
    ht (Or.inl one_ne_zero)
  rw [one_mul] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (1 : ℝ≥0∞) < ∞ from ENNReal.one_lt_top))] with c hc hct
  obtain ⟨δ, hδ, hδt, hb⟩ := h c hc hct
  have hle : μ ≤ Measure.mkMetric (c • g) := by
    apply Measure.le_mkMetric _ _ δ hδ
    intro t hd
    rcases t.eq_empty_or_nonempty with he | hn
    · simp [he]
    have hbd := isBounded_iff_ediam_ne_top.mpr (hd.trans_lt hδt).ne
    rw [Real.ediam_eq hbd] at hd ⊢
    exact (measure_mono (subset_Icc_csInf_csSup hbd.bddBelow hbd.bddAbove)).trans
      (hb _ _ (csInf_le_csSup hn hbd.bddBelow hbd.bddAbove) hd)
  exact (hle.trans (Measure.mkMetric_mono_smul (ne_of_lt hct)
    (ne_of_gt (one_pos.trans hc)) (EventuallyLE.refl _ _))) s

/-- Abstract form of (G5). The approximating covers may have varying countable
index sets. The interval hypothesis determines the normalization. -/
theorem identify_of_covers {μ : Measure ℝ} [IsFiniteMeasure μ] {K : Set ℝ}
    {g : ℝ≥0∞ → ℝ≥0∞} (hK : ∀ᵐ x ∂μ, x ∈ K) (hb : SharpBound μ g)
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] (U : ∀ n, ι n → Set ℝ)
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, ∀ i, ediam (U n i) ≤ r n)
    (hc : ∀ᶠ n in atTop, K ⊆ ⋃ i, U n i)
    (hs : Tendsto (fun n => ∑' i, g (ediam (U n i))) atTop (𝓝 (μ univ))) :
    μ = (Measure.mkMetric g).restrict K ∧
      Tendsto (fun n => ∑' i, g (ediam (U n i))) atTop (𝓝 ((Measure.mkMetric g) K)) := by
  have hl : μ ≤ (Measure.mkMetric g).restrict K := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hK] using
      (Measure.restrict_mono (Subset.refl K) hb.le)
  have hu := Measure.mkMetric_le_liminf_tsum K r hr U hd hc g
  rw [hs.liminf_eq] at hu
  have he : μ univ = (Measure.mkMetric g).restrict K univ :=
    le_antisymm (hl _) (by rwa [Measure.restrict_apply_univ])
  refine ⟨Measure.eq_of_le_of_measure_univ_eq hl he, ?_⟩
  rw [Measure.restrict_apply_univ] at he
  rwa [← he]

end MillsMeasure
