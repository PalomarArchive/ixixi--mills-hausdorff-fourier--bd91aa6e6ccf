module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-! The exponent comparisons in the two exponential sum estimates. -/
@[expose] public noncomputable section
namespace MillsMeasure

def δ : ℝ := 1/36

/-- In Type I, M = P^u, F = P^v. The four estimates are for the small
derivative, exceptional lengths, partition boundaries and integer crossings. -/
theorem typeI_savings {u v : ℝ} (hu : 3/5 ≤ u)
    (hv : 1/2 - δ ≤ v) (hv' : v ≤ 1 + δ) :
    1/3 + u - v ≤ u - δ ∧ u - 1/20 ≤ u - δ ∧
    1/3 + 1/20 ≤ u - δ ∧ v - u + 1/20 ≤ u - δ := by
  unfold δ at *
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Ignoring bounded dyadic factors and integer rounding, log_P H. -/
def blockExponent (u v : ℝ) : ℝ := min (1 - u - 1/3 - δ) (1 + u - 4*δ - v)

/-- In Type II, M is the smaller factor. T has exponent v + log_P H - (1-u). -/
theorem typeII_savings {u v : ℝ} (hu : 1/5 ≤ u) (hu' : u ≤ 1/2)
    (hv : 1/2 - δ ≤ v) (hv' : v ≤ 1 + δ) :
    2*δ ≤ blockExponent u v ∧
    u + 1/3 + blockExponent u v ≤ 1 - δ ∧
    4*δ ≤ v + blockExponent u v - (1-u) ∧
    v + blockExponent u v - (1-u) ≤ 2*u - 4*δ := by
  unfold blockExponent δ at *
  rcases le_total (1 - u - 1/3 - 1/36) (1 + u - 4*(1/36) - v) with h | h
  · rw [min_eq_left h]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  · rw [min_eq_right h]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

/-- Uniform slack for summing dyadic blocks. Here t stands for 1/m. -/
theorem dyadic_margin {α : ℝ} (hα : α < 1/37) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → -δ - t + α * (1 + δ + t) ≤ -ε := by
  unfold δ
  refine ⟨1/36 - α * (1 + 1/36), by linarith, fun t ht => ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ 1 - α by linarith) ht]

theorem margin_38_terms :
    δ - 2/75 * (1 + δ) = 1/2700 ∧ (1 : ℝ) < 2/75 * 38 := by
  norm_num [δ]

end MillsMeasure
