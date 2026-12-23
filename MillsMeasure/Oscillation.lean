module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Cancellation within a single band of first differences. The inverse
increment is expressed with a real monotone coefficient so that summation
by parts only costs one inverse power of the distance to the integers. -/
@[expose] public noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace MillsMeasure

def wave (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_int (k : ℤ) : wave k = 1 := by
  unfold wave
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem wave_sub_int (x : ℝ) (k : ℤ) : wave (x-k) = wave x := by
  rw [sub_eq_add_neg,← Int.cast_neg,wave_add,wave_int,mul_one]

def slopeFactor (x : ℝ) := -cos (π*x) / (2 * sin (π*x))
def inverseStep (x : ℝ) : ℂ := -(1/2) + slopeFactor x * Complex.I

theorem inverseStep_mul {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    inverseStep x * (wave x - 1) = 1 := by
  have hπ := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos hπ hx)
    (show π*x < π by nlinarith)
  unfold wave inverseStep slopeFactor
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show 2 * π * x = 2 * (π*x) by ring, cos_two_mul, sin_two_mul]
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im] <;>
    field_simp <;> nlinarith [sin_sq_add_cos_sq (π*x),
      congrArg (fun t : ℝ => t * cos (π*x)) (sin_sq_add_cos_sq (π*x))]

theorem slopeFactor_mono {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    slopeFactor x ≤ slopeFactor y := by
  have hπ := pi_pos
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos hπ hx)
    (show π*x < π by nlinarith)
  have ht := sin_pos_of_pos_of_lt_pi (mul_pos hπ (hx.trans_le hxy))
    (show π*y < π by nlinarith)
  have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ π*y - π*x by nlinarith) (by nlinarith)
  rw [sin_sub] at h
  rw [slopeFactor,slopeFactor,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem band_sin {x η : ℝ} (hη : 0 < η) (hx : η ≤ x) (hy : x ≤ 1-η) :
    2 * η ≤ sin (π*x) := by
  have hπ := pi_pos
  rcases le_total (π*x) (π/2) with h | h
  · have ht := mul_le_sin (show 0 ≤ π*x by nlinarith) h
    rw [show 2 / π * (π*x) = 2*x by field_simp] at ht
    linarith
  · have ht := mul_le_sin (show 0 ≤ π-π*x by nlinarith) (by linarith)
    rw [sin_pi_sub,show 2 / π * (π-π*x) = 2*(1-x) by field_simp] at ht
    linarith

theorem inverseStep_norm {x η : ℝ} (hη : 0 < η) (hx : η ≤ x) (hy : x ≤ 1-η) :
    ‖inverseStep x‖ ≤ 1 / η ∧ |slopeFactor x| ≤ 1 / η := by
  have hs := band_sin hη hx hy
  have hpos : 0 < sin (π*x) := by linarith
  have hb : |slopeFactor x| ≤ 1 / (4*η) := by
    rw [slopeFactor,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*sin (π*x))]
    exact div_le_div₀ zero_le_one (abs_cos_le_one _) (by positivity) (by linarith)
  have hh : 1/2 + 1/(4*η) ≤ 1/η := by field_simp; linarith
  refine ⟨(norm_add_le _ _).trans ?_, by linarith⟩
  rw [norm_neg,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
  linarith

theorem inverseStep_dist {x y : ℝ} (hx : 0 < x) (hy : y < 1) (hxy : x ≤ y) :
    ‖inverseStep x - inverseStep y‖ = slopeFactor y - slopeFactor x := by
  have he : inverseStep x - inverseStep y =
      ((slopeFactor x - slopeFactor y : ℝ) : ℂ) * Complex.I := by
    unfold inverseStep
    rw [Complex.ofReal_sub]
    ring
  rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (slopeFactor_mono hx hy hxy)),neg_sub]

theorem wave_step (x y : ℝ) (k : ℤ) (h : 0 < y-x-k) (h' : y-x-k < 1) :
    inverseStep (y-x-k) * (wave y - wave x) = wave x := by
  have hs := inverseStep_mul h h'
  rw [wave_sub_int] at hs
  have he : wave y - wave x = (wave (y-x) - 1) * wave x := by
    rw [sub_mul,one_mul,← wave_add,sub_add_cancel]
  rw [he,← mul_assoc,hs,one_mul]

/-- Kusmin–Landau estimate for increasing first differences in one band.
The terminal value of g is used, but no difference beyond it is needed. -/
theorem increasing_band (g : ℕ → ℝ) (l u : ℕ) (k : ℤ) {η : ℝ} (hη : 0 < η)
    (hb : ∀ i ∈ Ico l u, η ≤ g (i+1) - g i - k ∧ g (i+1) - g i - k ≤ 1-η)
    (hm : ∀ i ∈ Ico l u, ∀ j ∈ Ico l u, i ≤ j →
      g (i+1) - g i ≤ g (j+1) - g j) :
    ‖∑ i ∈ Ico l u, wave (g i)‖ ≤ 4 / η := by
  by_cases hlu : l < u
  swap
  · rw [Ico_eq_empty_of_le (le_of_not_gt hlu),sum_empty,norm_zero]
    positivity
  let t (i : ℕ) := min i (u-1)
  let z (i : ℕ) := g (t i + 1) - g (t i) - k
  let v (i : ℕ) := inverseStep (z i) * wave (g i)
  have ht (i) (hi : l ≤ i) : t i ∈ Ico l u := by rw [mem_Ico]; unfold t; omega
  have hz (i) (hi : l ≤ i) : η ≤ z i ∧ z i ≤ 1-η := hb _ (ht i hi)
  have hv (i) (hi : l ≤ i) : ‖v i‖ ≤ 1/η ∧ |slopeFactor (z i)| ≤ 1/η := by
    unfold v
    rw [norm_mul,norm_wave,mul_one]
    exact inverseStep_norm hη (hz i hi).1 (hz i hi).2
  have he (i) (hi : l ≤ i) (hu : i ≤ u) :
      ‖(∑ j ∈ Ico l i, wave (g j)) + v l - v i‖ ≤ slopeFactor (z i) - slopeFactor (z l) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have ht' : t i = i := by unfold t; omega
      have hstep : inverseStep (z i) * (wave (g (i+1)) - wave (g i)) = wave (g i) := by
        have ha := hz i hi
        unfold z at ha ⊢
        rw [ht'] at ha ⊢
        exact wave_step _ _ _ (by linarith) (by linarith)
      have hv' : wave (g i) + v i - v (i+1) =
          (inverseStep (z i) - inverseStep (z (i+1))) * wave (g (i+1)) := by
        unfold v
        rw [mul_sub] at hstep
        rw [sub_mul, sub_eq_iff_eq_add.mp hstep]
      have hi' := hi.trans (Nat.le_succ i)
      have hm' : z i ≤ z (i+1) :=
        sub_le_sub (hm _ (ht i hi) _ (ht (i+1) hi') (by unfold t; omega)) le_rfl
      have hdist := inverseStep_dist (hη.trans_le (hz i hi).1)
        (show z (i+1) < 1 by linarith [(hz (i+1) hi').2]) hm'
      rw [sum_Ico_succ_top hi]
      have ha := ih (by omega)
      let A := (∑ j ∈ Ico l i, wave (g j)) + v l - v i
      have heq : (∑ j ∈ Ico l i, wave (g j)) + wave (g i) + v l - v (i+1) =
          A + (wave (g i) + v i - v (i+1)) := by unfold A; ring
      rw [heq,hv']
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_wave, mul_one,hdist]
      unfold A
      linarith
  have hh := he u hlu.le le_rfl
  let A := ∑ i ∈ Ico l u, wave (g i)
  calc
    _ = ‖(A + v l - v u) + v u - v l‖ := by rw [sub_add_cancel,add_sub_cancel_right]
    _ ≤ ‖A + v l - v u‖ + ‖v u‖ + ‖v l‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by
      have h₁ := hv u hlu.le
      have h₂ := hv l le_rfl
      unfold A
      rw [show 4 / η = 4 * (1 / η) by ring]
      linarith [(abs_le.mp h₁.2).2, (abs_le.mp h₂.2).1]

end MillsMeasure
