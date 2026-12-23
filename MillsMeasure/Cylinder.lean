module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Reciprocal cylinders. The exponent m is 3^j in the prime tree. -/
@[expose] public section
noncomputable section
open Real Set
namespace MillsMeasure

def edge (m p : ℝ) : ℝ := p ^ (-(1 / m) : ℝ)
def cylinder (m p : ℝ) : Set ℝ := Ioc (edge m (p + 1)) (edge m p)
def width (m p : ℝ) : ℝ := edge m p - edge m (p + 1)

variable {m p q : ℝ}

theorem edge_pos (m : ℝ) (hp : 0 < p) : 0 < edge m p := rpow_pos_of_pos hp _

theorem edge_anti (hm : 0 < m) : StrictAntiOn (edge m) (Ioi 0) :=
  fun _ hx _ _ h => rpow_lt_rpow_of_neg hx h (neg_neg_of_pos (one_div_pos.mpr hm))

theorem width_pos (hm : 0 < m) (hp : 0 < p) : 0 < width m p :=
  sub_pos.mpr (edge_anti hm hp (by exact add_pos hp one_pos) (lt_add_one p))

theorem edge_cube (hm : 0 < m) (hp : 0 < p) : edge (3 * m) (p ^ 3) = edge m p := by
  unfold edge
  rw [← rpow_natCast_mul hp.le]
  congr 1
  push_cast
  field_simp

theorem child_subset (hm : 0 < m) (hp : 0 < p) (hl : p^3 ≤ q) (hu : q + 1 ≤ (p + 1)^3) :
    cylinder (3 * m) q ⊆ cylinder m p := by
  have hq := (pow_pos hp 3).trans_le hl
  have ha := (edge_anti (show 0 < 3 * m by positivity)).antitoneOn
  apply Ioc_subset_Ioc
  · rw [← edge_cube hm (add_pos hp one_pos)]
    exact ha (add_pos hq one_pos) (pow_pos (add_pos hp one_pos) _) hu
  · rw [← edge_cube hm hp]
    exact ha (pow_pos hp _) hq hl

private theorem deriv_edge (hm : 0 < m) (hp : 0 < p) :
    HasDerivAt (edge m) (-(edge m p / (m * p))) p := by
  convert hasDerivAt_rpow_const (p := -(1 / m)) (Or.inl hp.ne') using 1
  · rfl
  rw [rpow_sub_one hp.ne']
  unfold edge
  field_simp

theorem width_bounds (hm : 0 < m) (hp : 0 < p) :
    edge m (p + 1) / (m * (p + 1)) ≤ width m p ∧ width m p ≤ edge m p / (m * p) := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (edge m)
    (fun t => -(edge m t / (m * t))) (lt_add_one p)
    (fun t ht => (deriv_edge hm (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => deriv_edge hm (hp.trans ht.1))
  have hc0 := hp.trans hc.1
  have hp1 := add_pos hp one_pos
  have hw : width m p = edge m c / (m * c) := by
    rw [add_sub_cancel_left, div_one] at he
    unfold width
    linarith
  rw [hw]
  have ha := (edge_anti hm).antitoneOn
  constructor
  · exact div_le_div₀ (edge_pos m hc0).le (ha hc0 hp1 hc.2.le)
      (by positivity) (mul_le_mul_of_nonneg_left hc.2.le hm.le)
  · exact div_le_div₀ (edge_pos m hp).le (ha hp hc0 hc.1.le)
      (by positivity) (mul_le_mul_of_nonneg_left hc.1.le hm.le)

private theorem edge_ratio (hm : 1 ≤ m) (hp : 0 < p) :
    p * edge m p ≤ (p + 1) * edge m (p + 1) := by
  have he : 0 ≤ 1 + -(1 / m) := by
    linarith [one_div_le_one_div_of_le one_pos hm]
  have h := rpow_le_rpow hp.le (lt_add_one p).le he
  rwa [rpow_add hp, rpow_add (add_pos hp one_pos), rpow_one, rpow_one] at h

/-- Two-sided bounds with relative error O(1/p), uniform in m ≥ 1. -/
theorem parent_child_width (hm : 1 ≤ m) (hp : 0 < p) (hl : p^3 ≤ q) (hu : q + 1 ≤ (p+1)^3) :
    3 * p^4 / (p + 1)^2 * width (3*m) q ≤ width m p ∧
    width m p ≤ 3 * (p + 1)^4 / p^2 * width (3*m) q := by
  have hm0 := one_pos.trans_le hm
  have hm3 : 0 < 3*m := by positivity
  have hp1 := add_pos hp one_pos
  have hq := (pow_pos hp 3).trans_le hl
  have hq1 := add_pos hq one_pos
  have ha := (edge_anti hm3).antitoneOn
  have hlo : edge m (p+1) ≤ edge (3*m) (q+1) := by
    rw [← edge_cube hm0 hp1]
    exact ha hq1 (pow_pos hp1 _) hu
  have hhi : edge (3*m) q ≤ edge m p := by
    rw [← edge_cube hm0 hp]
    exact ha (pow_pos hp _) hq hl
  obtain ⟨pl,pu⟩ := width_bounds hm0 hp
  obtain ⟨ql,qu⟩ := width_bounds hm3 hq
  have hc := edge_ratio hm hp
  have hqlo : edge m (p+1) / (3*m * (p+1)^3) ≤ width (3*m) q :=
    le_trans (div_le_div₀ (edge_pos _ hq1).le hlo (by positivity)
      (mul_le_mul_of_nonneg_left hu hm3.le)) ql
  have hqhi : width (3*m) q ≤ edge m p / (3*m * p^3) :=
    qu.trans (div_le_div₀ (edge_pos _ hp).le hhi (by positivity)
      (mul_le_mul_of_nonneg_left hl hm3.le))
  constructor
  · refine (mul_le_mul_of_nonneg_left hqhi (by positivity : 0 ≤ 3*p^4/(p+1)^2)).trans
      (le_trans ?_ pl)
    field_simp
    linarith
  · refine pu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hqlo
      (by positivity : 0 ≤ 3*(p+1)^4/p^2)))
    field_simp
    linarith

end MillsMeasure
