module

public import MillsMeasure.Rates

/-! The initial stage is either the full first test, or one fixed
cylinder. We start each section at the level where it is specified. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory BoundedContinuousFunction
namespace MillsMeasure

theorem uniform_block {S : Set ℝ} (hs : SchoenfeldInput) (hS : S ⊆ K)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37)
    {j n : ℕ} {g : ℕ → ℕ} (h : Compatible j n g) (l : ℕ) (ξ : ℝ) :
    ‖blockIntegral S j n l ξ‖ * (1+|ξ|)^α ≤ 4*2^l*R (log (2*2^l)) := by
  obtain ⟨hs₁,hs₂⟩ := block_estimates h hs hS l ξ
  have hp : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  have hr := R_pos (log_pos (show (1:ℝ) < 2*2^l by linarith))
  have hm := one_pos.trans_le (exp_ge_one n)
  have hu : edge (exponent n) (2^l) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos hp (neg_nonpos.mpr (by positivity))
  have hh := transition ha.le (by linarith) (abs_nonneg ξ)
    (le_rfl : (1:ℝ) ≤ 1) (norm_nonneg _) (fun _ => hs₁.trans
      (show R (log (2*2^l)) * edge (exponent n) (2^l) ≤ 2*2^l * R (log (2*2^l)) from
        (mul_le_of_le_one_right hr.le hu).trans
          (le_mul_of_one_le_left hr.le (by linarith)))) (by rw [mul_one]; exact hs₂)
  rw [one_rpow] at hh
  exact hh.trans_eq (by ring)

theorem uniform_change {S : Set ℝ} (hs : SchoenfeldInput) (hS : S ⊆ K)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) (j l : ℕ) (ξ : ℝ) :
    ‖changeBlock S j l ξ‖ * (1+|ξ|)^α ≤ 8*2^l*R (log (2*2^l)) := by
  rw [changeBlock]
  refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
  rw [add_mul]
  have h₁ : Compatible (j+1) (j+1) id := Or.inl ⟨rfl,rfl⟩
  have h₂ : Compatible j (j+1) parent := Or.inr ⟨rfl,rfl⟩
  linarith [uniform_block hs hS ha ha' h₁ l ξ,uniform_block hs hS ha ha' h₂ l ξ]

theorem first_tail (hs : SchoenfeldInput) {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) :
    ∀ᶠ l : ℕ in atTop, ∀ ξ : ℝ,
      ‖blockIntegral K 0 0 l ξ‖ * (1+|ξ|)^α ≤ 8*((2:ℝ)^l)^(-slack α) := by
  obtain ⟨he,he',he''⟩ := slack_bounds ha ha'
  have ht : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventual_R_double he he')] with l hr ξ
  let p := (2:ℝ)^l
  have hp : 1 ≤ p := one_le_pow₀ (by norm_num)
  have hp' := one_pos.trans_le hp
  have hb := R_pos (log_pos (show 1 < 2*p by linarith))
  have h₀ : Compatible 0 0 id := Or.inl ⟨rfl,rfl⟩
  obtain ⟨hl,hu⟩ := block_estimates h₀ hs (Set.Subset.refl K) l ξ
  have hed : edge (exponent 0) p = p^(-(1/3):ℝ) := by norm_num [edge,exponent]
  have hc : R (log (2*p)) * edge (exponent 0) p ≤ 2 * R (log (2*p))*p^(-(1/3):ℝ) := by
    rw [hed]; gcongr; linarith
  have hh : 2*p * R (log (2*p)) ≤ 2 * R (log (2*p))*p^(-(1/3):ℝ)*p^2 := by
    rw [mul_assoc (2 * R _) _ _,← rpow_two,← rpow_add hp',mul_right_comm 2 p]
    exact mul_le_mul_of_nonneg_left (self_le_rpow_of_one_le hp (by norm_num)) (by positivity)
  refine (transition ha.le (by linarith) (abs_nonneg ξ) (one_le_pow₀ hp (n := 2))
    (norm_nonneg _) (fun _ => hl.trans hc) (hu.trans hh)).trans ?_
  calc
    _ ≤ 2*(2*(2*p^(slack α))*p^(-(1/3):ℝ))*(p^2)^α := by gcongr
    _ = 8*p^(-1/3+2*α+slack α) := by
      rw [← rpow_two,← rpow_mul hp'.le,rpow_add hp',rpow_add hp',neg_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hp he'') (by norm_num)

theorem initial_tail (hs : SchoenfeldInput) {α : ℝ} (ha : 0 < α) (ha' : α < 1/37)
    {S : Set ℝ} {k : ℕ} (h : Starts S k) :
    ∀ᶠ l : ℕ in atTop, ∀ ξ : ℝ,
      ‖blockIntegral S k k l ξ‖ * (1+|ξ|)^α ≤ 8*((2:ℝ)^l)^(-slack α) := by
  have hS := h.admissible.subset
  rcases h with ⟨rfl,rfl⟩ | ⟨p,hp,rfl⟩
  · exact first_tail hs ha ha'
  have ht : Tendsto (fun l : ℕ => (2:ℕ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_gt_atTop p)] with l hl ξ
  have hz : blockIntegral (prefixSet k p) k k l ξ = 0 := by
    rw [block_grid (step_self _) hs hS]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt := hl.trans_le (Finset.mem_Ico.mp hi).1
    have hn : i ∉ labels (prefixSet k p) k := by
      rintro ⟨hi₀,x,hx,hx'⟩
      exact Set.disjoint_left.mp (cylinder_disjoint hp.1 hi₀ hlt.ne k) hx.2 hx'
    rw [id_eq,mark_eq_zero hn,zero_mul]
  rw [hz,norm_zero,zero_mul]
  positivity

end MillsMeasure
