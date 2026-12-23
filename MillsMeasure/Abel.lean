module

public import MillsMeasure.Oscillation

/-! Partial summation with a local variation term. In a partition into
derivative bands the jumps of the original weight must be charged just once. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

def jumps (w : ℕ → ℂ) (S : Finset ℕ) := ∑ i ∈ S, ‖w (i+1) - w i‖

theorem jumps_mono (w : ℕ → ℂ) {S T : Finset ℕ} (h : S ⊆ T) :
    jumps w S ≤ jumps w T := sum_le_sum_of_subset_of_nonneg h fun _ _ _ => norm_nonneg _

theorem jumps_nonneg (w : ℕ → ℂ) (S : Finset ℕ) : 0 ≤ jumps w S :=
  sum_nonneg fun _ _ => norm_nonneg _

variable {l u : ℕ} {w z : ℕ → ℂ} {B : ℝ}

/-- Estimate a weighted sum from all its unweighted initial sums. -/
theorem abel_bound (w : ℕ → ℂ) (hB : 0 ≤ B)
    (hs : ∀ n, l ≤ n → n ≤ u → ‖∑ i ∈ Ico l n, z i‖ ≤ B) :
    ‖∑ i ∈ Ico l u, w i * z i‖ ≤ (‖w u‖ + jumps w (Ico l u)) * B := by
  have h (n) (hn : l ≤ n) (hn' : n ≤ u) :
      ‖(∑ i ∈ Ico l n, w i * z i) - w n * (∑ i ∈ Ico l n, z i)‖ ≤ jumps w (Ico l n) * B := by
    induction n, hn using Nat.le_induction with
    | base => simp [jumps]
    | succ n hn ih =>
      let S := ∑ i ∈ Ico l n, z i
      let A := ∑ i ∈ Ico l n, w i * z i
      have he : A + w n * z n - w (n+1) * (S + z n) =
          A - w n * S + (w n - w (n+1)) * (S + z n) := by ring
      rw [sum_Ico_succ_top hn,sum_Ico_succ_top hn,he]
      refine (norm_add_le _ _).trans ?_
      have ha := hs _ (hn.trans (Nat.le_succ n)) hn'
      rw [sum_Ico_succ_top hn] at ha
      rw [jumps,sum_Ico_succ_top hn,add_mul,norm_mul,norm_sub_rev (w n)]
      exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  by_cases hlu : l ≤ u
  · let A := ∑ i ∈ Ico l u, w i * z i
    let C := w u * ∑ i ∈ Ico l u, z i
    change ‖A‖ ≤ _
    rw [add_mul,add_comm]
    calc
      ‖A‖ = ‖A - C + C‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (h u hlu le_rfl)
        (by unfold C; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hs u hlu le_rfl) (norm_nonneg _)))
  · rw [Ico_eq_empty_of_le (le_of_not_ge hlu),sum_empty,norm_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) (jumps_nonneg _ _)) hB

theorem weighted_trivial (hw : ∀ i, ‖w i‖ ≤ 1) (g : ℕ → ℝ) (S : Finset ℕ) :
    ‖∑ i ∈ S, w i * wave (g i)‖ ≤ (S.card:ℝ) := by
  simpa using norm_sum_le_of_le S (f := fun i => w i * wave (g i))
    (n := fun _ => 1) (fun i _ => by rw [norm_mul,norm_wave,mul_one]; exact hw i)

end MillsMeasure
