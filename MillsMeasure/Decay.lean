module

public import MillsMeasure.Sumset
public import MillsMeasure.Exponents

/-! Telescoping dyadic block estimates. The block bound and convergence
of the finite tests remain analytic inputs. -/
@[expose] public noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology
namespace MillsMeasure

/-- At step n, block k corresponds to P = 2^(n+k). Smaller blocks vanish.
The bound is uniform in the step, the block and the frequency. -/
theorem decay_of_blocks {μ : Measure ℝ} {α C q : ℝ}
    (hC : 0 < C) (hq : 0 ≤ q) (hq' : q < 1)
    (A : ℕ → ℝ → ℂ) (D : ℕ → ℕ → ℝ → ℂ)
    (hlim : ∀ ξ, Tendsto (fun n => A n ξ) atTop (𝓝 (transform μ ξ)))
    (hstart : ∀ ξ, ‖A 0 ξ‖ ≤ C * (1 + |ξ|) ^ (-α))
    (hstep : ∀ n ξ, HasSum (fun k => D n k ξ) (A (n+1) ξ - A n ξ))
    (hb : ∀ n k ξ, ‖D n k ξ‖ ≤ C * (1 + |ξ|) ^ (-α) * q^(n+k)) :
    Decay μ α := by
  have hr : 0 < 1 - q := sub_pos.mpr hq'
  refine ⟨C + C * (1-q)⁻¹ ^ 2, by positivity, fun ξ => ?_⟩
  let B := C * (1 + |ξ|) ^ (-α)
  have hB : 0 < B := by unfold B; positivity
  have hg := hasSum_geometric_of_lt_one hq hq'
  have hd (n : ℕ) : ‖A (n+1) ξ - A n ξ‖ ≤ B * q^n * (1-q)⁻¹ := by
    refine (hstep n ξ).norm_le_of_bounded (hg.mul_left (B * q^n)) ?_
    intro k
    rw [mul_assoc, ← pow_add]
    exact hb n k ξ
  have hsum := (hg.mul_left B).mul_right (1-q)⁻¹
  apply le_of_tendsto (hlim ξ).norm
  refine Eventually.of_forall fun n => ?_
  have htel : A n ξ = A 0 ξ + ∑ i ∈ range n, (A (i+1) ξ - A i ξ) := by
    rw [sum_range_sub (fun i => A i ξ), add_sub_cancel]
  calc
    ‖A n ξ‖ ≤ ‖A 0 ξ‖ + ‖∑ i ∈ range n, (A (i+1) ξ - A i ξ)‖ := by
      conv_lhs => rw [htel]
      exact norm_add_le _ _
    _ ≤ B + ∑ i ∈ range n, B * q^i * (1-q)⁻¹ :=
      add_le_add (hstart ξ) ((norm_sum_le _ _).trans (sum_le_sum fun i _ => hd i))
    _ ≤ B + B * (1-q)⁻¹ * (1-q)⁻¹ :=
      add_le_add le_rfl ((hsum.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq
        hsum.tsum_eq)
    _ = _ := by unfold B; ring

/-- The exponential saving from (17) allows a geometric majorant even
after losing half of the uniform margin to subpolynomial factors. -/
theorem block_ratio {α : ℝ} (h : α < 1/37) :
    ∃ ε q : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧
      ∀ t : ℝ, 0 ≤ t → (2 : ℝ) ^ (-δ - t + α * (1 + δ + t) + ε) ≤ q := by
  obtain ⟨η, hη, hbound⟩ := dyadic_margin h
  refine ⟨η/2, 2 ^ (-(η/2)), by positivity, by positivity,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith), fun t ht => ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hbound t ht])

end MillsMeasure
