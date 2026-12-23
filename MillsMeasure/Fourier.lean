module

public import MillsMeasure.Initial
public import MillsMeasure.Dimension

/-! Theorem 1.2 and Corollary 1.3. The arithmetic input is the same
one as in the exact gauge theorem. -/
@[expose] public noncomputable section
open Real Set MeasureTheory Filter BoundedContinuousFunction
namespace MillsMeasure

theorem fill_head {ι : Type*} {f : ℕ → ι → ℝ} {b : ℕ → ℝ} {e D : ℝ}
    (hh : ∀ l i, f l i ≤ b l)
    (ht : ∀ᶠ l : ℕ in atTop, ∀ i, f l i ≤ D * ((2:ℝ)^l)^(-e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l i, f l i ≤ C * ((2:ℝ)^(-e))^l := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let a (l : ℕ) := |b l| / ((2:ℝ)^(-e))^l
  let B := ∑ i ∈ Finset.range N, a i
  have h₀ (l : ℕ) : 0 ≤ a l := by unfold a; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => h₀ i
  refine ⟨1+|D|+B,by positivity,fun l i => ?_⟩
  rcases le_or_gt N l with h | h
  · refine (hN l h i).trans ?_
    rw [← rpow_natCast_mul (by norm_num),mul_comm (l:ℝ),rpow_mul_natCast (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (by positivity)
  · have hs : a l ≤ B := Finset.single_le_sum (fun i _ => h₀ i) (Finset.mem_range.mpr h)
    exact (hh l i).trans ((le_abs_self _).trans ((div_le_iff₀ (by positivity)).mp
      (hs.trans (by linarith [abs_nonneg D]))))

theorem reverse_weight {x t C q α : ℝ} (h : x*(1+|t|)^α ≤ C*q) :
    x ≤ C*(1+|t|)^(-α)*q := by
  rw [rpow_neg (by positivity),mul_right_comm,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem change_relation (S : Set ℝ) (k n l : ℕ) (ξ : ℝ) :
    dyadicDifference S k n l ξ = changeBlock S (n+k) (n+l) (-ξ) := by
  simp only [dyadicDifference,changeBlock,blockIntegral,neg_mul,mul_neg]

theorem decay_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) : Decay (hausdorff.restrict S) α := by
  obtain ⟨k,hk⟩ := h.starts
  let q := (2:ℝ)^(-slack α)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos
    (slack_bounds ha ha').1)
  have hk₀ : Compatible k k id := Or.inl ⟨rfl,rfl⟩
  obtain ⟨C,hC,hinit⟩ := fill_head
    (f := fun l ξ => ‖blockIntegral S k k l ξ‖ * (1+|ξ|)^α)
    (uniform_block hs h.subset ha ha' hk₀) (initial_tail hs ha ha' hk)
  obtain ⟨D,hD,hstep⟩ := fill_head
    (f := fun l (i : ℕ × ℝ) => ‖changeBlock S (i.1+k) l i.2‖ * (1+|i.2|)^α)
    (fun l i => uniform_change hs h.subset ha ha' _ l i.2)
    ((change_tail hs ha ha').mono fun _ ht i => ht S k hk _ (Nat.le_add_left _ _) i.2)
  let E := C*(1-q)⁻¹+D
  have hr := sub_pos.mpr hq'
  have hE : 0 < E := by unfold E; positivity
  refine decay_of_stage_estimates hs h k hE hq.le hq' ?_ ?_
  · intro ξ
    have ht := dyadic_stage_sum hs h.subset (Nat.zero_le k) le_rfl ξ
    have hb (l : ℕ) :
        ‖∫ x in dyadicBand k (0+l), innerProbChar (-(2*π)*ξ) x ∂stage S k‖ ≤
          C*(1+|ξ|)^(-α)*q^l := by
      have hh := hinit l (-ξ)
      rw [abs_neg] at hh
      simpa only [blockIntegral,Nat.zero_add,mul_neg,neg_mul] using reverse_weight hh
    have hg := (hasSum_geometric_of_lt_one hq.le hq').mul_left (C*(1+|ξ|)^(-α))
    refine (ht.norm_le_of_bounded hg hb).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  · intro n l ξ
    have hh : ‖changeBlock S (n+k) (n+l) (-ξ)‖ * (1+|-ξ|)^α ≤ D*q^(n+l) :=
      hstep (n+l) (n,-ξ)
    rw [abs_neg,← change_relation] at hh
    exact (reverse_weight hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
        (by positivity))

theorem dimension_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S) :
    2/37 ≤ fourierDimension S :=
  dimension_of_section_decay hs h fun j p hp _ _ ha ha' =>
    decay_of_input hs (Or.inr ⟨j,p,hp,rfl⟩) ha ha'

theorem intervals_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    {n : ℕ} (hn : 38 ≤ n) : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S n := by
  have ht : (38:ℝ) ≤ n := by exact_mod_cast hn
  exact interval_of_section_decay hs h (α := 2/75) (by linarith) fun j p hp _ =>
    decay_of_input hs (Or.inr ⟨j,p,hp,rfl⟩) (by norm_num) (by norm_num)

end MillsMeasure
