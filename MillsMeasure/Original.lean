module

public import MillsMeasure.Exact

/-! Transport of the gauge along Lipschitz maps on a set. This will
also give positive finite mass in the original Mills variable. -/
@[expose] public noncomputable section
open Real Set MeasureTheory Metric Filter
open scoped Topology ENNReal
namespace MillsMeasure

private theorem dilate_cost {c : ℝ} (hc : 1 ≤ c) {u v : ℝ≥0∞}
    (hu : u ≤ ENNReal.ofReal c * v)
    (hv : ENNReal.ofReal c * v ≤ ENNReal.ofReal (exp (-1))) :
    cost u ≤ ENNReal.ofReal c * cost v := by
  have hc0 := one_pos.trans_le hc
  have ht := hv.trans_lt ENNReal.ofReal_lt_top
  have he : (ENNReal.ofReal c * v).toReal = c * v.toReal := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc0.le]
  have hx := ENNReal.toReal_mono ht.ne hu
  have hy := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [he] at hx
  rw [he,ENNReal.toReal_ofReal (exp_pos _).le] at hy
  unfold cost
  rw [← ENNReal.ofReal_mul hc0.le]
  refine ENNReal.ofReal_le_ofReal ((gauge_mono ⟨ENNReal.toReal_nonneg,hx.trans hy⟩
    ⟨by positivity,hy⟩ hx).trans ?_)
  rcases eq_or_lt_of_le (show 0 ≤ v.toReal from ENNReal.toReal_nonneg) with h|h
  · simp [← h]
  have ht0 := mul_pos hc0 h
  have hl : 1 ≤ log (c*v.toReal)⁻¹ := by
    rw [log_inv]
    linarith [(log_le_iff_le_exp ht0).mpr hy]
  have hR := R_mono hl (log_le_log (inv_pos.mpr ht0)
    ((inv_le_inv₀ ht0 h).mpr (le_mul_of_one_le_left h.le hc)))
  unfold gauge
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left hR ht0.le

theorem image_gauge_le {S : Set ℝ} {f : ℝ → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ c * |x - y|) :
    hausdorff (f '' S) ≤ ENNReal.ofReal c * hausdorff S := by
  let C := ENNReal.ofReal c
  have ht : C ≠ ∞ := ENNReal.ofReal_ne_top
  have h0 : 0 < C := ENNReal.ofReal_pos.mpr (one_pos.trans_le hc)
  unfold hausdorff
  rw [← OuterMeasure.coe_mkMetric]
  change OuterMeasure.mkMetric cost (f '' S) ≤ (C • OuterMeasure.mkMetric cost) S
  rw [← OuterMeasure.mkMetric_smul cost ht h0.ne']
  unfold OuterMeasure.mkMetric
  rw [OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  refine iSup_le fun r => ?_
  rw [OuterMeasure.iSup_apply]
  refine iSup_le fun hr => ?_
  let μ := OuterMeasure.mkMetric'.pre (fun A : Set ℝ => cost (ediam A)) r
  let ν := OuterMeasure.restrict S (OuterMeasure.comap f μ)
  have hlim : Tendsto (fun d : ℝ≥0∞ => C*d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ≥0∞) ≤ 𝓝 0)) (Or.inr ht) (a := C)
  obtain ⟨d,hd,hrd⟩ := ((show ∀ᶠ d : ℝ≥0∞ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (hlim.eventually (ge_mem_nhds (lt_min hr (ENNReal.ofReal_pos.mpr (exp_pos (-1))))))).exists
  have bound : ν ≤ OuterMeasure.mkMetric (C • cost) := by
    apply OuterMeasure.le_mkMetric _ _ d hd
    intro A ha
    have hm := (mul_le_mul_right ha C).trans hrd
    have hD : ediam (f '' (A ∩ S)) ≤ C * ediam A := by
      apply ediam_le
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      refine le_trans ?_ (mul_le_mul_right (edist_le_ediam_of_mem hx.1 hy.1) C)
      unfold C
      rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,← ENNReal.ofReal_mul
        (show 0 ≤ c by linarith)]
      exact ENNReal.ofReal_le_ofReal (hf _ hx.2 _ hy.2)
    unfold ν
    rw [OuterMeasure.restrict_apply,OuterMeasure.comap_apply]
    exact (OuterMeasure.mkMetric'.pre_le (hD.trans (le_min_iff.mp hm).1)).trans
      (dilate_cost hc hD (le_min_iff.mp hm).2)
  have hS := bound S
  simp only [ν,OuterMeasure.restrict_apply,inter_self,OuterMeasure.comap_apply] at hS
  exact hS

/-- A section before taking reciprocals. -/
def originalPrefix (j p : ℕ) := {A ∈ W₃ | ⌊A ^ exponent j⌋₊ = p}

theorem prefix_image (j : ℕ) {p : ℕ} (hp : 0 < p) :
    (fun x : ℝ => x⁻¹) '' originalPrefix j p = prefixSet j p := by
  ext x
  constructor
  · rintro ⟨A,⟨ha,he⟩,rfl⟩
    exact ⟨⟨A,ha,rfl⟩,(mem_cylinder_iff (one_pos.trans ha.1) hp j).mpr he⟩
  · rintro ⟨⟨A,ha,rfl⟩,hc⟩
    exact ⟨A,⟨ha,(mem_cylinder_iff (one_pos.trans ha.1) hp j).mp hc⟩,rfl⟩

theorem compare_original (j : ℕ) {p : ℕ} (hp : 0 < p) :
    hausdorff (prefixSet j p) ≤ hausdorff (originalPrefix j p) ∧
    hausdorff (originalPrefix j p) ≤
      ENNReal.ofReal (((p:ℝ)+1)^2) * hausdorff (prefixSet j p) := by
  let S := originalPrefix j p
  let f := fun x : ℝ => x⁻¹
  have hb (x : ℝ) (hx : x ∈ S) : 1 ≤ x ∧ x ≤ (p:ℝ)+1 := by
    have he := (Nat.floor_eq_iff (pow_nonneg (one_pos.trans hx.1.1).le _)).mp hx.2
    exact ⟨hx.1.1.le,(le_self_pow₀ hx.1.1.le (exponent_pos j).ne').trans he.2.le⟩
  have hdist (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      |x-y| = x*y*|f x - f y| := by
    have hxp := one_pos.trans_le (hb x hx).1
    have hyp := one_pos.trans_le (hb y hy).1
    unfold f
    rw [inv_sub_inv hxp.ne' hyp.ne',abs_div,abs_of_pos (mul_pos hxp hyp),abs_sub_comm y x,
      mul_div_cancel₀ _ (mul_pos hxp hyp).ne']
  rw [← prefix_image j hp]
  change hausdorff (f '' S) ≤ hausdorff S ∧ hausdorff S ≤ _ * hausdorff (f '' S)
  constructor
  · have h : hausdorff (f '' S) ≤ ENNReal.ofReal 1 * hausdorff S := by
      refine image_gauge_le le_rfl fun x hx y hy => ?_
      rw [one_mul,hdist x hx y hy]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
        (hb x hx).1 (hb y hy).1)
    simpa using h
  · have he : f '' (f '' S) = S := by simp [image_image,f]
    conv => lhs; rw [← he]
    refine image_gauge_le (one_le_pow₀ (by simp)) ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hxy : x*y ≤ ((p:ℝ)+1)^2 := by
      rw [sq]
      exact mul_le_mul (hb x hx).2 (hb y hy).2 (zero_le_one.trans (hb y hy).1) (by positivity)
    simp only [show ∀ x, f (f x) = x from fun _ => inv_inv _]
    rw [hdist x hx y hy]
    exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)

end MillsMeasure
