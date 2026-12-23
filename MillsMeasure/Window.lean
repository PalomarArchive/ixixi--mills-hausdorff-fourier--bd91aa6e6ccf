module

public import MillsMeasure.Extension
public import MillsMeasure.FD2

/-! Variation of the previous tests, including truncation to a subinterval. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

open Classical in
def mark (S : Set ℝ) (j i : ℕ) : ℂ := if i ∈ labels S j then 1 else 0

theorem norm_mark (S : Set ℝ) (j i : ℕ) : ‖mark S j i‖ ≤ 1 := by
  unfold mark
  split <;> simp

theorem mark_eq_zero {S : Set ℝ} {j i : ℕ} (h : i ∉ labels S j) : mark S j i = 0 := by
  simp [mark,h]

theorem jumps_product {w z : ℕ → ℂ} {W Z : ℝ} {l u : ℕ}
    (hw : ∀ i ∈ Icc l u, ‖w i‖ ≤ W) (hz : ∀ i ∈ Icc l u, ‖z i‖ ≤ Z) :
    jumps (fun i => w i * z i) (Ico l u) ≤
      W * jumps z (Ico l u) + jumps w (Ico l u) * Z := by
  simp only [jumps,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  rw [show w (i+1) * z (i+1) - w i * z i =
    w (i+1)*(z (i+1)-z i) + (w (i+1)-w i)*z i by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hw _ (mem_Icc.mpr ⟨by omega,hu⟩))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hz _ (mem_Icc.mpr ⟨hl,hu.le⟩)) (norm_nonneg _))

def pane (P u i : ℕ) : ℂ := if i ∈ Ico P u then 1 else 0

theorem jumps_pane (P u l : ℕ) : jumps (pane P u) (Ico 0 l) ≤ 2 := by
  have ht (i) : ‖pane P u (i+1)-pane P u i‖ ≤
      (if i+1 = P then (1:ℝ) else 0) + (if i+1 = u then 1 else 0) := by
    simp only [pane,mem_Ico]
    split_ifs <;> norm_num
    all_goals omega
  have he (a : ℕ) : (∑ i ∈ Ico 0 l, if i+1 = a then (1:ℝ) else 0) ≤ 1 := by
    refine (sum_le_sum (g := fun i => if i = a-1 then (1:ℝ) else 0)
      (fun i _ => ?_)).trans ?_
    · split_ifs <;> norm_num
      all_goals omega
    · rw [sum_ite_eq']
      split <;> simp
  exact (sum_le_sum (s := Ico 0 l) (fun i _ => ht i)).trans
    (by rw [sum_add_distrib]; linarith [he P,he u])

def testWindow (S : Set ℝ) (j P u i : ℕ) := pane P u i * mark S j (parent i)

theorem test_jumps (S : Set ℝ) (j P u l : ℕ) :
    jumps (testWindow S j P u) (Ico 0 l) ≤ 2 + 2*parent u := by
  let w := mark S j
  let z (i : ℕ) := w (parent (min i u))
  have he : testWindow S j P u = fun i => pane P u i * z i := by
    ext i
    by_cases h : i ∈ Ico P u
    · simp [testWindow,w,z,min_eq_left (mem_Ico.mp h).2.le]
    · simp [testWindow,pane,h]
  have ht (i : ℕ) : ‖z (i+1) - z i‖ ≤
      2 * ((parent (min (i+1) u):ℝ) - parent (min i u)) := by
    have hm := parent_mono (min_le_min_right u (Nat.le_succ i))
    rcases hm.eq_or_lt with hh | hh
    · simp [z,hh]
    · have hp : (parent (min i u):ℝ) + 1 ≤ parent (min (i+1) u) := by exact_mod_cast hh
      have hz (i) : ‖z i‖ ≤ 1 := norm_mark _ _ _
      exact (norm_sub_le _ _).trans (by linarith [hz i,hz (i+1)])
  have hz : jumps z (Ico 0 l) ≤ 2 * parent u := by
    refine (sum_le_sum (s := Ico 0 l) fun i _ => ht i).trans ?_
    rw [← mul_sum,sum_Ico_sub (fun i => (parent (min i u):ℝ)) (Nat.zero_le l)]
    gcongr
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
      (parent_mono (min_le_right _ _)))
  have hp (i) (_ : i ∈ Icc 0 l) : ‖pane P u i‖ ≤ 1 := by unfold pane; split <;> simp
  rw [he]
  refine (jumps_product hp (z := z) (Z := 1) (fun i _ => norm_mark _ _ _)).trans ?_
  linarith [jumps_pane P u l]

theorem test_window {P u : ℕ} {Z : ℝ} (hz : 1 ≤ Z) (hp : (P:ℝ) = Z^180)
    (hu : u ≤ 2*P) (S : Set ℝ) (j : ℕ) :
    Window (testWindow S j P u) P Z 7 := by
  have ht : (parent u:ℝ) ≤ 2*Z^60 := by
    have he : (parent u:ℝ)^3 ≤ 2*P := by exact_mod_cast (parent_le u).trans hu
    apply le_of_not_gt
    intro h
    have hk := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
    nlinarith [show 0 ≤ Z^180 by positivity]
  refine ⟨fun i => ?_,fun i hi => ?_,fun i => ?_,by norm_num⟩
  · by_cases h : i ∈ Ico P u
    · simpa [testWindow,pane,h] using norm_mark S j (parent i)
    · simp [testWindow,pane,h]
  · by_contra hn
    have ht' : i ∉ Ico P u := fun h => hn (Ico_subset_Ico_right hu h)
    simp [testWindow,pane,ht'] at hi
  · linarith [one_le_pow₀ hz (n := 60),test_jumps S j P u i]

end MillsMeasure
