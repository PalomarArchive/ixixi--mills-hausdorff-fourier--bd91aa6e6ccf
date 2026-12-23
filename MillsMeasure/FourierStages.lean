module

public import MillsMeasure.Weak
public import MillsMeasure.Decay

/-! The actual Fourier differences on dyadic ranges of the new variable
t = (1/x)^m. This formulation is before the change of variables. -/
@[expose] public noncomputable section
open Real Filter Set MeasureTheory BoundedContinuousFunction
open scoped Topology ENNReal
namespace MillsMeasure

variable {S : Set ℝ}

theorem transform_limit_of_input (hs : SchoenfeldInput) (h : Admissible S) (ξ : ℝ) :
    Tendsto (fun n => transform (stage S n) ξ) atTop
      (𝓝 (transform (hausdorff.restrict S) ξ)) := by
  obtain ⟨μ,he,ht⟩ := weak_of_input hs h
  have hi := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
    (innerProbChar (-(2*π)*ξ))
  rw [← he]
  simp_rw [transform_charFun, charFun_eq_integral_innerProbChar]
  exact hi

def dyadicBand (j l : ℕ) : Set ℝ :=
  (fun x : ℝ => x⁻¹ ^ exponent j) ⁻¹' Ico ((2:ℝ)^l) (2^(l+1))

def dyadicDifference (S : Set ℝ) (k n l : ℕ) (ξ : ℝ) : ℂ :=
  let B := dyadicBand (n+k+1) (n+l)
  let f := innerProbChar (-(2*π)*ξ)
  (∫ x in B, f x ∂stage S (n+k+1)) - ∫ x in B, f x ∂stage S (n+k)

theorem dyadic_measurable (j l : ℕ) : MeasurableSet (dyadicBand j l) :=
  (measurable_inv.pow_const _ ) measurableSet_Ico

theorem dyadic_disjoint (j n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun l => dyadicBand j (n+l))) := by
  have hd (k l : ℕ) (hkl : k < l) : Disjoint (dyadicBand j (n+k)) (dyadicBand j (n+l)) := by
    apply Disjoint.preimage
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hle : (2:ℝ)^(n+k+1) ≤ 2^(n+l) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact hx.2.not_ge (hle.trans hy.1)
  intro k l hkl
  exact hkl.lt_or_gt.elim (hd k l) fun h => (hd l k h).symm

theorem power_label {A : ℝ} (ha : A ∈ W₃) (j : ℕ) : 2^j ≤ label A j := by
  induction j with
  | zero => exact (ha.2 0).pos
  | succ j ih =>
    have h := (mem_children.mp (label_step ha j)).2.1
    have hl : 2 ≤ label A j := (ha.2 j).two_le
    rw [pow_succ]
    exact (Nat.mul_le_mul ih (show 2 ≤ label A j ^ 2 by nlinarith)).trans
      (by rw [show label A j * label A j ^ 2 = label A j ^ 3 by ring]; exact h.le)

theorem dyadic_cover (h : S ⊆ K) {n i j : ℕ} (hi : n ≤ i) (hj : i ≤ j) :
    band S i ⊆ ⋃ l, dyadicBand j (n+l) := by
  intro x hx
  obtain ⟨q,hq⟩ := mem_iUnion.mp hx
  obtain ⟨A,ha,he⟩ := prefix_label (to_K_label h q)
  have hx0 := (edge_pos _ (show (0:ℝ) < q.val+1 by positivity)).trans hq.1
  have hx' := cell_in_unit q hq
  have hp := (mem_cylinder_iff (inv_pos.mpr hx0) q.property.1 i).mp (by simpa [cell] using hq)
  have hx1 := (one_le_inv₀ hx0).mpr hx'.2
  have hlow : (2:ℝ)^n ≤ x⁻¹ ^ exponent j := by
    have hl : 2^n ≤ q.val :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans ((power_label ha i).trans_eq he)
    have hu := Nat.floor_le (pow_nonneg (inv_pos.mpr hx0).le (exponent i))
    rw [hp] at hu
    exact (le_trans (by exact_mod_cast hl : (2:ℝ)^n ≤ q.val) hu).trans
      (pow_le_pow_right₀ hx1 (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_succ hj)))
  obtain ⟨k,hl,hu⟩ := exists_nat_pow_near (one_le_pow₀ hx1 (n := exponent j))
    (by norm_num : (1:ℝ) < 2)
  have hkn : n ≤ k := by
    by_contra! hh
    exact hu.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh).trans hlow)
  exact mem_iUnion.mpr ⟨k-n, by rw [Nat.add_sub_of_le hkn]; exact ⟨hl,hu⟩⟩

theorem dyadic_stage_sum (hs : SchoenfeldInput) (h : S ⊆ K)
    {n i j : ℕ} (hi : n ≤ i) (hj : i ≤ j) (ξ : ℝ) :
    HasSum (fun l => ∫ x in dyadicBand j (n+l), innerProbChar (-(2*π)*ξ) x ∂stage S i)
      (transform (stage S i) ξ) := by
  have := stage_finite hs h i
  have hi' : Integrable (innerProbChar (-(2*π)*ξ)) (stage S i) :=
    (innerProbChar _).integrable _
  have ha : ∀ᵐ x ∂stage S i, x ∈ ⋃ l, dyadicBand j (n+l) :=
    (stage_ae S i).mono fun _ hx => dyadic_cover h hi hj hx
  have ht := hasSum_integral_iUnion (fun _ => dyadic_measurable _ _)
    (dyadic_disjoint j n) hi'.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem ha] at ht
  rw [transform_charFun, charFun_eq_integral_innerProbChar]
  exact ht

theorem dyadic_difference_sum (hs : SchoenfeldInput) (h : S ⊆ K) (k n : ℕ) (ξ : ℝ) :
    HasSum (fun l => dyadicDifference S k n l ξ)
      (transform (stage S (n+k+1)) ξ - transform (stage S (n+k)) ξ) :=
  (dyadic_stage_sum hs h (Nat.le_add_right n k |>.trans (Nat.le_succ _)) le_rfl ξ).sub
    (dyadic_stage_sum hs h (Nat.le_add_right n k) (Nat.le_succ _) ξ)

theorem decay_of_stage_estimates (hs : SchoenfeldInput) (h : Admissible S)
    (k : ℕ) {α C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q) (hq' : q < 1)
    (hstart : ∀ ξ : ℝ, ‖transform (stage S k) ξ‖ ≤ C * (1 + |ξ|) ^ (-α))
    (hb : ∀ n l : ℕ, ∀ ξ : ℝ, ‖dyadicDifference S k n l ξ‖ ≤
      C * (1 + |ξ|) ^ (-α) * q^(n+l)) : Decay (hausdorff.restrict S) α := by
  apply decay_of_blocks hC hq hq' (fun n => transform (stage S (n+k)))
    (dyadicDifference S k) (fun ξ => (transform_limit_of_input hs h ξ).comp
      (tendsto_add_atTop_nat k)) (by simpa using hstart) _ hb
  intro n ξ
  rw [show n+1+k = n+k+1 by omega]
  exact dyadic_difference_sum hs h.subset _ _ _

end MillsMeasure
