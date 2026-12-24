module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section


/- Statements for Comparator. See Solution for the independent proofs. -/

open Real Filter MeasureTheory Set
open scoped ENNReal Topology
namespace MillsCertificate

theorem analytic_product {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (hc : ∀ i, 1 < c i) (d : ℝ) (hd : 1 < d) (F : (ι → ℝ) → ℝ)
    (hf : AnalyticOnNhd ℝ F {x | ∀ i, 1 < x i}) :
    let W := fun b : ℝ => {x : ℝ | 1 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (b ^ n)⌋₊}
    Set.MapsTo F {x | ∀ i, x i ∈ W (c i)} (W d) ↔
      (∃ a ∈ W d, ∀ x : ι → ℝ, (∀ i, 1 < x i) → F x = a) ∨
      ∃ (i : ι) (s k : ℤ), 1 ≤ s ∧ 1 ≤ s + k ∧ d = c i ^ s ∧
        ∀ x : ι → ℝ, (∀ j, 1 < x j) → F x = (x i) ^ (c i ^ k) :=
  by sorry

theorem dimension :
    let W := fun c : ℝ => {x : ℝ | 1 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (c ^ n)⌋₊}
    let S := fun c : ℝ => fun p : ℕ => {x ∈ W c | ⌊x ^ c⌋₊ = p}
    (∀ c : ℝ, 1 < c → dimH (W c) = 1) ∧
    (∀ c : ℝ, 2 < c → ∀ᶠ p : ℕ in atTop, p.Prime → dimH (S c p) = 1) ∧
    ∃ D : ℝ, 0 < D ∧ ∀ {c : ℝ}, 1 < c → c ≤ 2 →
      ∀ᶠ Y : ℝ in atTop, ∀ T : Finset ℕ,
        (∀ p ∈ T, p.Prime ∧ dimH (S c p) < 1 ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
        (T.card:ℝ) ≤ D*Y^(2-c)*(Real.log Y)^2 :=
  by sorry

theorem measure_and_decay (S : Set ℝ) :
    let K := (fun A : ℝ => A⁻¹) '' {A : ℝ | 1 < A ∧ ∀ n : ℕ, Nat.Prime ⌊A ^ (3^(n+1) : ℕ)⌋₊}
    let edge := fun m p : ℝ => p ^ (-(1 / m) : ℝ)
    let cell := fun n p : ℕ =>
      let m : ℝ := ↑(3^(n+1) : ℕ)
      Ioc (edge m (p + 1)) (edge m p)
    let labels := fun (U : Set ℝ) (n : ℕ) => {p : ℕ | 0 < p ∧ (U ∩ cell n p).Nonempty}
    let h := fun d : ℝ≥0∞ =>
      let r := (min d (ENNReal.ofReal (exp (-1)))).toReal
      let L := log r⁻¹
      ENNReal.ofReal (r * (√L * exp ((log L)^2 / (2 * log 3))))
    let μ : Measure ℝ := Measure.mkMetric h
    (S = K ∨ ∃ j p : ℕ, p ∈ labels K j ∧ S = K ∩ cell j p) →
    (0 < μ S ∧ μ S < ∞) ∧
    Tendsto (fun n => ∑' p : labels S n, h (Metric.ediam (cell n p.val)))
      atTop (𝓝 (μ S)) ∧
    (∀ α : ℝ, 0 < α → α < 1/37 → ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ,
      ‖∫ x in S, Complex.exp (↑(-2*π*x*ξ : ℝ) * Complex.I) ∂μ‖ ≤
        C * (1 + |ξ|)^(-α)) ∧
    ∀ n : ℕ, 3 ≤ n → ∃ a b : ℝ, a < b ∧ ∀ x ∈ Ioo a b, ∃ y : Fin n → ℝ,
        (∀ i, y i ∈ S) ∧ ∑ i, y i = x :=
  by sorry

end MillsCertificate
