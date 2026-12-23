module

public import MillsMeasure.Substitution

/-! Exact integral formula for the difference of two consecutive stages. -/
@[expose] public noncomputable section
open Real Set MeasureTheory
namespace MillsMeasure

def tuned (n : ℕ) (ξ v : ℝ) : Phase := ⟨1/exponent n,ξ,v⟩

def sample (S : Set ℝ) (j i : ℕ) (ξ v : ℝ) :=
  (amp j (j+1) (i+v):ℂ) *
    ((mark S j (parent i) * osc (j+1) ξ (i+v)) * ((primeLog v i:ℂ)-1))

def changeBlock (S : Set ℝ) (j l : ℕ) (ξ : ℝ) :=
  blockIntegral S (j+1) (j+1) l ξ - blockIntegral S j (j+1) l ξ

theorem sample_continuous (S : Set ℝ) (j i : ℕ) (hi : 1 < i) (ξ : ℝ) :
    ContinuousOn (sample S j i ξ) (uIcc 0 1) := by
  have h₀ : (1:ℝ) < i := by exact_mod_cast hi
  have hm := one_pos.trans_le (exp_ge_one j)
  have hn := one_pos.trans_le (exp_ge_one (j+1))
  rw [uIcc_of_le zero_le_one]
  intro v hv
  have ht : 1 < (i:ℝ)+v := by linarith [hv.1]
  have hh := one_pos.trans ht
  have hlog := log_pos ht
  apply ContinuousAt.continuousWithinAt
  unfold sample amp osc jac primeLog edge R wave
  split <;> fun_prop (disch := first | positivity | left; positivity)

variable {S : Set ℝ} {k j i N l : ℕ}

theorem mark_child (r : Regular N) (hs : SchoenfeldInput)
    (h : Starts S k) (hj : k ≤ j) (hn : N ≤ i) (v : ℝ) :
    mark S (j+1) i * (log (i+v):ℂ) = mark S j (parent i) * primeLog v i := by
  classical
  simp only [mark,primeLog,r.new_test hs h hj hn]
  split_ifs <;> simp_all

theorem unit_difference (r : Regular N) (hs : SchoenfeldInput)
    (h : Starts S k) (hj : k ≤ j) (hn : N ≤ i) (ξ : ℝ) :
    mark S (j+1) i * unitIntegral (j+1) (j+1) i ξ -
      mark S j (parent i) * unitIntegral j (j+1) i ξ =
        ∫ v in (0:ℝ)..1, sample S j i ξ v := by
  have hi := r.two.trans hn
  have h₁ : 1 < (i:ℝ) := by exact_mod_cast hi
  let f (n : ℕ) (z : ℂ) (v : ℝ) :=
    z * ((amp n (j+1) (i+v) : ℂ) * osc (j+1) ξ (i+v))
  have hint (n : ℕ) (z : ℂ) : IntervalIntegrable (f n z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro v hv
    have hm := one_pos.trans_le (exp_ge_one n)
    have hm' := one_pos.trans_le (exp_ge_one (j+1))
    have ht : 1 < (i:ℝ)+v := by linarith [hv.1]
    have ht' := one_pos.trans ht
    have hl := log_pos ht
    apply ContinuousAt.continuousWithinAt
    unfold f amp osc jac edge R wave
    fun_prop (disch := first | positivity | left; positivity)
  have hi' : 0 < i := by omega
  rw [unit_substitution hi',unit_substitution hi',← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (hint _ _) (hint _ _)]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  change f _ _ v - f _ _ v = _
  unfold f sample
  rw [amp_next j (show 1 < (i:ℝ)+v by linarith [hv.1]),Complex.ofReal_mul]
  have he := mark_child r hs h hj hn v
  rw [← mul_assoc,← mul_assoc,he]
  ring

theorem block_difference (r : Regular N) (hs : SchoenfeldInput)
    (h : Starts S k) (hj : k ≤ j) (hl : N ≤ 2^l) (ξ : ℝ) :
    changeBlock S j l ξ =
      ∫ v in (0:ℝ)..1, ∑ i ∈ Finset.Ico (2^l:ℕ) (2*2^l), sample S j i ξ v := by
  have hi (i) (hi : i ∈ Finset.Ico (2^l:ℕ) (2*2^l)) := hl.trans (Finset.mem_Ico.mp hi).1
  rw [changeBlock,block_grid (step_self _) hs h.admissible.subset,
    block_grid (step_previous _) hs h.admissible.subset,← Finset.sum_sub_distrib,
    intervalIntegral.integral_finsetSum (fun i hh =>
      (sample_continuous S j i (r.two.trans (hi i hh)) ξ).intervalIntegrable)]
  exact Finset.sum_congr rfl fun i hh => unit_difference r hs h hj (hi i hh) ξ

theorem sample_prefix {P u : ℕ} (hu : u ≤ 2*P) (S : Set ℝ) (j : ℕ) (ξ v : ℝ) :
    (∑ i ∈ Finset.Ico P u,
      (mark S j (parent i) * osc (j+1) ξ (i+v)) * ((primeLog v i:ℂ)-1)) =
    (tuned (j+1) ξ v).shiftedSum P (testWindow S j P u) := by
  refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset
    (s₁ := Finset.Ico P u) (Finset.Ico_subset_Ico_right hu) ?_)
  · intro i hi
    simp [Phase.kernel,testWindow,pane,hi,tuned,osc,Phase.value,edge]
  · intro i hi hn
    simp [Phase.kernel,testWindow,pane,hn]

end MillsMeasure
