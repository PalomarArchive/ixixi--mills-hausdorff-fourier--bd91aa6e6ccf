module

public import MillsMeasure.Blocks
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Derivatives of the shifted power phase. The mixed derivatives retain
the additional factor a = 1/m, even when the shift is nonzero. -/
@[expose] public noncomputable section
namespace MillsMeasure

structure Phase where
  a : ℝ
  ξ : ℝ
  v : ℝ

namespace Phase

variable (s : Phase)

def value (x y : ℝ) : ℝ := s.ξ * (x*y+s.v)^(-s.a)
def dx (x y : ℝ) : ℝ := -s.a * s.ξ * y * (x*y+s.v)^(-s.a-1)
def dxx (x y : ℝ) : ℝ := s.a * (1+s.a) * s.ξ * y^2 * (x*y+s.v)^(-s.a-1-1)
def dyx (x y : ℝ) : ℝ :=
  s.a * s.ξ * (x*y+s.v)^(-s.a-1-1) * (s.a*x*y-s.v)
def dyxx (x y : ℝ) : ℝ :=
  s.a * (1+s.a) * s.ξ * y * (x*y+s.v)^(-s.a-1-1-1) * (2*s.v-s.a*x*y)

variable {x y : ℝ}

theorem deriv_value (hz : 0 < x*y+s.v) :
    HasDerivAt (fun t => s.value t y) (s.dx x y) x := by
  have h := (((hasDerivAt_id' x).mul_const y).add_const s.v).rpow_const
    (p := -s.a) (Or.inl hz.ne')
  unfold value dx
  convert h.const_mul s.ξ using 1
  ring

theorem deriv_dx (hz : 0 < x*y+s.v) :
    HasDerivAt (fun t => s.dx t y) (s.dxx x y) x := by
  have h := (((hasDerivAt_id' x).mul_const y).add_const s.v).rpow_const
    (p := -s.a-1) (Or.inl hz.ne')
  unfold dx dxx
  convert h.const_mul (-s.a * s.ξ * y) using 1
  ring

theorem deriv_yx (hz : 0 < x*y+s.v) :
    HasDerivAt (s.dx x) (s.dyx x y) y := by
  have h := (((hasDerivAt_id' y).const_mul x).add_const s.v).rpow_const
    (p := -s.a-1) (Or.inl hz.ne')
  unfold dx dyx
  convert ((hasDerivAt_id' y).const_mul (-s.a*s.ξ)).mul h using 1
  rw [Real.rpow_sub_one hz.ne' (-s.a-1)]
  field_simp
  ring

theorem deriv_yxx (hz : 0 < x*y+s.v) :
    HasDerivAt (s.dxx x) (s.dyxx x y) y := by
  have h := (((hasDerivAt_id' y).const_mul x).add_const s.v).rpow_const
    (p := -s.a-1-1) (Or.inl hz.ne')
  unfold dxx dyxx
  convert (((hasDerivAt_id' y).pow 2).const_mul (s.a*(1+s.a)*s.ξ)).mul h using 1
  simp only [Pi.pow_apply]
  have he := Real.rpow_sub_one hz.ne' (-s.a-1-1)
  rw [← (eq_div_iff hz.ne').mp he]
  ring

def size (t : ℝ) := s.a * s.ξ * t^(-s.a)

def ratio (x y : ℝ) := x*y / (x*y+s.v)
def gap (x y k : ℝ) := (s.a*x*y-k*s.v) / (x*y+s.v)

theorem scaled (hz : 0 < x*y+s.v) :
    -s.dx x y * x = s.size (x*y+s.v) * s.ratio x y ∧
    s.dxx x y * x^2 = (1+s.a) * s.size (x*y+s.v) * (s.ratio x y)^2 ∧
    s.dyx x y * x * y = s.size (x*y+s.v) * s.ratio x y * s.gap x y 1 ∧
    -s.dyxx x y * x^2 * y =
      (1+s.a) * s.size (x*y+s.v) * (s.ratio x y)^2 * s.gap x y 2 := by
  unfold dx dxx dyx dyxx size ratio gap
  simp only [Real.rpow_sub_one hz.ne']
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end Phase
end MillsMeasure
