module

public import MillsMeasure.MainResults
public import MillsMeasure.Original

@[expose] public section


/-! Paper statements with the constant extension of the gauge, the explicit
Fourier integral and sums indexed by Fin n. -/
noncomputable section
open Real Filter MeasureTheory Set
open scoped ENNReal Topology Pointwise
namespace MillsMeasure

/-- Extend the small diameter formula constantly after exp(-1), also at infinity. -/
def paperCost (d : ℝ≥0∞) := cost (min d (ENNReal.ofReal (exp (-1))))

def paperMeasure : Measure ℝ := Measure.mkMetric paperCost

theorem paperCost_eq {d : ℝ≥0∞} (hd : d ≤ ENNReal.ofReal (exp (-1))) :
    paperCost d = cost d := by rw [paperCost,min_eq_left hd]

theorem paperMeasure_eq : paperMeasure = hausdorff := by
  apply extension_independent
  filter_upwards [gt_mem_nhds (ENNReal.ofReal_pos.mpr (exp_pos (-1)))] with d hd
  exact paperCost_eq hd.le

theorem paper_levelCost (S : Set ℝ) :
    (fun n => ∑' p : labels S n, paperCost (Metric.ediam (cell S n p))) =ᶠ[atTop]
      levelCost S := by
  filter_upwards [mesh_tendsto.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (exp_pos (-1))))] with n hn
  exact tsum_congr fun p => paperCost_eq ((cell_mesh S n p).trans hn.le)

/-- Theorem 1.1. Weak convergence is in the topology of finite Borel measures. -/
theorem theorem_1_1 {S : Set ℝ} (h : Admissible S) :
    (0 < paperMeasure S ∧ paperMeasure S < ∞) ∧
    Tendsto (fun n => ∑' p : labels S n, paperCost (Metric.ediam (cell S n p)))
      atTop (𝓝 (paperMeasure S)) ∧
    ∃ μ : FiniteMeasure ℝ, (μ : Measure ℝ) = paperMeasure.restrict S ∧
      Tendsto (finiteStage schoenfeld h) atTop (𝓝 μ) := by
  rw [paperMeasure_eq]
  refine ⟨?_,?_,weak_convergence h⟩
  · rcases h with rfl | ⟨j,p,hp,rfl⟩
    · exact exact_gauge.1
    · exact (exact_prefix hp).1
  · apply Tendsto.congr' (paper_levelCost S).symm
    rcases h with rfl | ⟨j,p,hp,rfl⟩
    · exact exact_gauge.2.2
    · exact (exact_prefix hp).2.2.2

/-- The consequence at the end of Section 3, in the original variable. -/
theorem original_section {j p : ℕ} (hp : p ∈ labels K j) :
    0 < paperMeasure (originalPrefix j p) ∧ paperMeasure (originalPrefix j p) < ∞ := by
  rw [paperMeasure_eq]
  obtain ⟨hl,hu⟩ := compare_original j hp.1
  obtain ⟨hpos,hfin⟩ := (exact_prefix hp).1
  exact ⟨hpos.trans_le hl,hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩

/-- Theorem 1.2 with the analytic normalization and all real frequencies. -/
theorem theorem_1_2 {S : Set ℝ} (h : Admissible S) {α : ℝ} (ha : 0 < α) (hb : α < 1/37) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖∫ x in S, Complex.exp (↑(-2*π*x*ξ : ℝ) * Complex.I) ∂paperMeasure‖ ≤
        C * (1 + |ξ|)^(-α) := by
  obtain ⟨C,hC,ht⟩ := fourier_decay h ha hb
  refine ⟨C,hC,fun ξ => ?_⟩
  rw [paperMeasure_eq]
  have he := ht ξ
  rw [transform_charFun,charFun_apply_real] at he
  refine le_trans (le_of_eq (congrArg _ (integral_congr_ae ?_))) he
  filter_upwards with x
  congr 2
  push_cast
  ring

theorem sum_representation {n : ℕ} {S : Set ℝ} {x : ℝ} (hx : x ∈ sums S n) :
    ∃ y : Fin n → ℝ, (∀ i, y i ∈ S) ∧ ∑ i, y i = x := by
  induction n generalizing x with
  | zero =>
    have he : x = 0 := hx
    exact ⟨fun _ => 0,fun i => Fin.elim0 i,by simp [he]⟩
  | succ n ih =>
    rw [sums] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨y,hy,he⟩ := ih ha
    refine ⟨Fin.cons b y,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hb
      | succ i => simpa using hy i
    · rw [Fin.sum_univ_succ]
      simp [he,add_comm]

/-- Corollary 1.3. The open intervals lie in the actual sums. -/
theorem corollary_1_3 {S : Set ℝ} (h : Admissible S) :
    2/37 ≤ fourierDimension S ∧ ∀ n : ℕ, 3 ≤ n →
      ∃ a b : ℝ, a < b ∧ ∀ x ∈ Ioo a b, ∃ y : Fin n → ℝ,
        (∀ i, y i ∈ S) ∧ ∑ i, y i = x := by
  refine ⟨fourier_dimension h,fun n hn => ?_⟩
  obtain ⟨a,b,hab,hi⟩ := sumset_interval h hn
  exact ⟨a,b,hab,fun _ hx => sum_representation (hi hx)⟩

end MillsMeasure
