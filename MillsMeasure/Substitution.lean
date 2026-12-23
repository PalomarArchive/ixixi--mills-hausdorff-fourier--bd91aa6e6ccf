module

public import MillsMeasure.StageGrid

/-! Change of variables inside each unit cylinder. The derivative is
negative, so reversal of the endpoints contributes a second minus sign. -/
@[expose] public noncomputable section
open Real Set MeasureTheory BoundedContinuousFunction Filter
open scoped ENNReal
namespace MillsMeasure

def jac (m t : ℝ) := edge m t / (m*t)
def amp (j n : ℕ) (t : ℝ) :=
  jac (exponent n) t * R ((exponent j : ℝ) / exponent n * log t)

def osc (n : ℕ) (ξ t : ℝ) := wave (ξ * edge (exponent n) t)

theorem char_wave (ξ x : ℝ) : innerProbChar (2*π*ξ) x = wave (ξ*x) := by
  rw [innerProbChar_apply,Real.inner_apply,wave]
  congr 3
  ring

theorem density_measurable (j : ℕ) :
    Measurable (fun x => ENNReal.ofReal (stageDensity j x)) := by
  unfold stageDensity R
  fun_prop

theorem density_nonneg (j : ℕ) (x : ℝ) : 0 ≤ stageDensity j x := by
  unfold stageDensity R
  positivity

theorem unit_interval {i : ℕ} (hi : 0 < i) (j n : ℕ) (ξ : ℝ) :
    unitIntegral j n i ξ =
      ∫ x in edge (exponent n) ((i:ℝ)+1)..edge (exponent n) i,
        (stageDensity j x : ℂ) * wave (ξ*x) := by
  have h₀ : 0 < (i:ℝ) := by positivity
  have hm := one_pos.trans_le (exp_ge_one n)
  have he := (edge_anti hm h₀ (by exact (show 0 < (i:ℝ)+1 by positivity)) (lt_add_one _)).le
  rw [unitIntegral,background,cylinder,restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul (density_measurable j)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),intervalIntegral.integral_of_le he]
  exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by
    rw [ENNReal.toReal_ofReal (density_nonneg j x),char_wave,Complex.real_smul]

theorem density_at_edge (j n : ℕ) {t : ℝ} (ht : 0 < t) :
    stageDensity j (edge (exponent n) t) =
      R ((exponent j:ℝ)/exponent n * log t) := by
  rw [stageDensity,edge,log_inv,log_rpow ht]
  congr 1
  ring

theorem substitute_edge {i : ℕ} (hi : 0 < i) (n : ℕ) (g : ℝ → ℂ) :
    (∫ x in edge (exponent n) ((i:ℝ)+1)..edge (exponent n) i, g x) =
    ∫ v in (0:ℝ)..1, (jac (exponent n) (i+v):ℂ) * g (edge (exponent n) (i+v)) := by
  let m : ℝ := exponent n
  have hm : 0 < m := one_pos.trans_le (exp_ge_one n)
  have h₀ : 0 < (i:ℝ) := by positivity
  have h₁ := lt_add_one (i:ℝ)
  have hc : ContinuousOn (edge m) (uIcc (i:ℝ) (i+1)) := by
    rw [uIcc_of_le h₁.le]
    exact fun t ht => (deriv_edge hm (h₀.trans_le ht.1)).continuousAt.continuousWithinAt
  have ht (x) (hx : x ∈ Ioo (min (i:ℝ) (i+1)) (max (i:ℝ) (i+1))) : 0 < x :=
    h₀.trans ((min_eq_left h₁.le) ▸ hx.1)
  have he := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (f' := fun t => -jac m t) (g := g) hc
    (fun x hx => deriv_edge hm (ht x hx)) (fun x hx => neg_nonpos.mpr
      (div_nonneg (edge_pos _ (ht x hx)).le (mul_pos hm (ht x hx)).le))
  have hh := intervalIntegral.integral_comp_add_left
    (a := (0:ℝ)) (b := 1) (fun t => (jac m t:ℂ) * g (edge m t)) i
  rw [add_zero] at hh
  rw [hh, intervalIntegral.integral_symm,← he]
  simp only [Function.comp_apply,neg_smul,intervalIntegral.integral_neg,neg_neg,Complex.real_smul]

theorem unit_substitution {i : ℕ} (hi : 0 < i) (j n : ℕ) (ξ : ℝ) :
    unitIntegral j n i ξ =
      ∫ v in (0:ℝ)..1, (amp j n (i+v):ℂ) * osc n ξ (i+v) := by
  rw [unit_interval hi,substitute_edge hi]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  have ht : 0 < (i:ℝ)+v := add_pos_of_pos_of_nonneg (by positivity) hv.1
  dsimp only
  rw [density_at_edge j n ht,amp,osc,Complex.ofReal_mul,mul_assoc]

theorem amp_next (j : ℕ) {t : ℝ} (ht : 1 < t) :
    amp (j+1) (j+1) t = log t * amp j (j+1) t := by
  have hm := one_pos.trans_le (exp_ge_one j)
  have he : (exponent (j+1):ℝ) = exponent j * (3:ℝ) := by
    rw [show exponent (j+1) = exponent j * 3 from pow_succ 3 _]
    push_cast
    rfl
  have hg := gauge_triple (show 0 < log t / 3 by have := log_pos ht; positivity)
  rw [show 3*(log t/3) = log t by ring] at hg
  rw [amp,amp,he,div_self (by positivity),one_mul,
    show (exponent j:ℝ) / (exponent j * (3:ℝ)) * log t = log t/3 by field_simp,hg]
  ring

end MillsMeasure
