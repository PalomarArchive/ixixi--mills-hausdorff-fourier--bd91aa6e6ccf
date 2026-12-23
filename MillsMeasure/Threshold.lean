module

public import MillsMeasure.High

/-! Combine the estimates on either side of the transition and remove
the frequency from the dyadic majorant. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory BoundedContinuousFunction
open scoped ComplexConjugate
namespace MillsMeasure

theorem block_neg (S : Set ℝ) (j n l : ℕ) (ξ : ℝ) :
    blockIntegral S j n l (-ξ) = conj (blockIntegral S j n l ξ) := by
  rw [blockIntegral,blockIntegral,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [char_wave,neg_mul,wave_neg])

theorem change_abs (S : Set ℝ) (j l : ℕ) (ξ : ℝ) :
    ‖changeBlock S j l ξ‖ = ‖changeBlock S j l |ξ|‖ := by
  rcases le_total 0 ξ with h | h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,changeBlock,changeBlock,block_neg,block_neg,← map_sub,Complex.norm_conj]

theorem transition {A T t y α : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : 0 ≤ t)
    (hT : 1 ≤ T) (hy : 0 ≤ y) (hl : t ≤ T → y ≤ A) (hh : t*y ≤ A*T) :
    y * (1+t)^α ≤ 2*A*T^α := by
  have h₀ := one_pos.trans_le hT
  have h₂ : (2:ℝ)^α ≤ 2 := rpow_le_self_of_one_le (by norm_num) ha'
  rcases le_total t T with h | h
  · calc
      _ ≤ A*(2*T)^α := mul_le_mul (hl h)
        (rpow_le_rpow (by positivity) (by linarith) ha) (by positivity) (hy.trans (hl h))
      _ ≤ _ := by
        rw [mul_rpow (by norm_num) h₀.le,← mul_assoc,mul_comm 2 A]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (hy.trans (hl h))) (by positivity)
  · have ht₀ := h₀.trans_le h
    have h₁ : 1 ≤ t/T := (one_le_div h₀).mpr h
    have hr : t^α ≤ t/T*T^α := by
      have he := mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le h₁ ha')
        (by positivity : 0 ≤ T^α)
      rwa [← mul_rpow (by positivity) h₀.le,div_mul_cancel₀ _ h₀.ne'] at he
    calc
      _ ≤ y*(2*t)^α := mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by positivity) (by linarith) ha) hy
      _ ≤ y*(2*(t/T*T^α)) := by
        rw [mul_rpow (by norm_num) ht]
        gcongr
      _ = 2*(t*y/T)*T^α := by ring
      _ ≤ _ := by gcongr; exact (div_le_iff₀ h₀).mpr hh

def threshold (m p : ℝ) := m * p^(1+δ) / edge m p

theorem threshold_one {m p : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p) : 1 ≤ threshold m p := by
  have he := edge_pos m (one_pos.trans_le hp)
  have he' : edge m p ≤ 1 := by
    have h₀ := one_pos.trans_le hm
    exact rpow_le_one_of_one_le_of_nonpos hp (by simp; positivity)
  exact (one_le_div he).mpr (he'.trans (one_le_mul_of_one_le_of_one_le hm
    (one_le_rpow hp (by norm_num [δ]))))

theorem frequency_iff {m p t : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    t ≤ threshold m p ↔ 1/m*t*edge m p ≤ p^(1+δ) := by
  have h₀ := one_pos.trans_le hm
  rw [threshold,le_div_iff₀ (edge_pos _ (one_pos.trans_le hp))]
  field_simp

theorem threshold_bound {m p α : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p) (ha : α ≤ 1) :
    edge m p * (threshold m p)^α ≤ m * p^((1+δ)*α) := by
  have h₀ := one_pos.trans_le hm
  have hp' := one_pos.trans_le hp
  have he := edge_pos m hp'
  have he' : edge m p ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr (by positivity))
  rw [threshold,div_rpow (by positivity) he.le,mul_rpow h₀.le (by positivity),
    rpow_mul hp'.le]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (edge m p)^α * (m * (p^(1+δ))^α) :=
      mul_le_mul (self_le_rpow_of_le_one he.le he' ha)
        (mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hm ha) (by positivity))
          (by positivity) (by positivity)
    _ = _ := by ring

end MillsMeasure
