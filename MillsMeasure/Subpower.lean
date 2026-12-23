module

public import MillsMeasure.Mangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Absorb constants, logarithms and divisor counts into arbitrary powers.
All thresholds here are independent of the phase and window. -/
@[expose] public noncomputable section
open Filter Real
open scoped Topology
namespace MillsMeasure

theorem eventually_log_power (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, C * log (2*x) ≤ x^r := by
  have h₁ : Tendsto (fun x : ℝ => log x / x^r) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 1 hr).tendsto_div_nhds_zero
  have h₂ : Tendsto (fun x : ℝ => log 2 / x^r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hr)
  have ht := (h₂.add h₁).const_mul C
  simp only [add_zero,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with x hx hx'
  rw [log_mul (by norm_num) hx'.ne']
  simp only [← add_div,← mul_div_assoc] at hx
  exact ((div_lt_one (by positivity)).mp hx).le

theorem all_divisors {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℝ in atTop, ∀ i : ℕ, (i:ℝ) ≤ 4*X → (i.divisors.card:ℝ) ≤ X^r := by
  have ht : 0 < r/2 := by positivity
  obtain ⟨C,hc,h⟩ := divisor_bound ht
  have hC : 0 < C := by linarith
  filter_upwards [(tendsto_rpow_atTop ht).eventually (eventually_ge_atTop (C*4^(r/2))),
    eventually_gt_atTop 0] with X hp hx i hi
  calc
    _ ≤ _ := h i
    _ ≤ C*(4*X)^(r/2) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) hi ht.le) hC.le
    _ = (C*4^(r/2))*X^(r/2) := by rw [mul_rpow (by norm_num) hx.le,mul_assoc]
    _ ≤ X^r := (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq
      (by rw [← rpow_add hx,add_halves])

theorem loss_bound {L A a k : ℝ} (hL : 1 ≤ L) (hA : 1000000 ≤ A)
    (ha : 0 < a) (ha' : 1/a ≤ A) (hk : 0 ≤ k) (hk' : k ≤ A) :
    (800000*k*L + k^2*2*(512/a + L)) * A^2 ≤ L * A^6 := by
  have hc : 1 ≤ A := by linarith
  have hp : 0 < L := by linarith
  have ht : 0 < A := by linarith
  have h₀ : 512/a + L ≤ 513*L*A := by
    rw [show 512/a = 512*(1/a) by ring]
    nlinarith
  have h₁ : 800000*k*L ≤ 800000*A^3*L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hk'.trans (le_self_pow₀ hc (by decide : (3:ℕ) ≠ 0))) (by norm_num)) hp.le
  have h₂ : k^2*2*(512/a+L) ≤ A^2*2*(513*L*A) := by gcongr
  refine (mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (sq_nonneg A)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ L*A^5),
    (by positivity : 0 < L*A^5)]

theorem root_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x^(1/180:ℝ))^n = x^((n:ℝ)/180) := by
  rw [← rpow_mul_natCast hx]
  congr 1
  ring

end MillsMeasure
