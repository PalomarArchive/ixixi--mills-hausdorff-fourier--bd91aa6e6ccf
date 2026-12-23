module

public import MillsMeasure.Correlation

/-! Freezing the product weight on a block, then applying Cauchy--Schwarz
in the other variable. All changes along a row are charged to that row. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

theorem jump_interval (w : ℕ → ℂ) {l n u : ℕ} (hl : l ≤ n) (hu : n ≤ u) :
    ‖w n - w l‖ ≤ jumps w (Ico l u) := by
  have h : ‖w n - w l‖ ≤ jumps w (Ico l n) := by
    induction n,hl using Nat.le_induction with
    | base => simp [jumps]
    | succ n hn ih =>
      rw [jumps,sum_Ico_succ_top hn,add_comm (∑ k ∈ Ico l n, ‖w (k+1) - w k‖)]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (w n) _).trans
        (add_le_add le_rfl (ih (by omega)))
  exact h.trans (jumps_mono _ (Ico_subset_Ico_right hu))

theorem product_jumps (w : ℕ → ℂ) (d l u : ℕ) :
    jumps (fun n => w (d*n)) (Ico l u) ≤ jumps w (Ico (d*l) (d*u)) := by
  rcases le_total l u with h | h
  · induction u,h using Nat.le_induction with
    | base => simp [jumps]
    | succ u hu ih =>
      have hd := Nat.mul_le_mul_left d hu
      have he := Nat.mul_le_mul_left d (Nat.le_succ u)
      rw [jumps,sum_Ico_succ_top hu,jumps,← sum_Ico_consecutive _ hd he]
      exact add_le_add ih (jump_interval _ he le_rfl)
  · simp [Ico_eq_empty_of_le h,Ico_eq_empty_of_le (Nat.mul_le_mul_left d h), jumps]

variable {a b w : ℕ → ℂ} {f : ℕ → ℕ → ℝ} {D : Finset ℕ}
  {N H B : ℕ} {X Y : ℝ}

def bilinear (D : Finset ℕ) (N U : ℕ) (a b w : ℕ → ℂ) (f : ℕ → ℕ → ℝ) :=
  ∑ d ∈ D, ∑ n ∈ Ico N U, a d * w (d*n) * term f b d n

def blockCost (D : Finset ℕ) (H : ℕ) (X Y : ℝ) :=
  √D.card * √((H:ℝ) * (D.card + 2 * rowCost H X Y))

def rowJumps (D : Finset ℕ) (w : ℕ → ℂ) (N U : ℕ) :=
  ∑ d ∈ D, jumps (fun n => w (d*n)) (Ico N U)

theorem frozen_bound (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Ico N (N+H), ∀ j ∈ Ico N (N+H), i < j →
      ‖correlation D f i j‖ ≤ X * √((j:ℝ)-i) + Y / √((j:ℝ)-i)) :
    ‖∑ d ∈ D, a d * w (d*N) * (∑ n ∈ Ico N (N+H), term f b d n)‖ ≤
      blockCost D H X Y := by
  let z (d) := ‖∑ n ∈ Ico N (N+H), term f b d n‖
  refine (norm_sum_le_of_le D (n := fun d => (1:ℝ) * z d) ?_).trans ?_
  · intro d _
    rw [norm_mul,norm_mul,one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (ha d)).trans (hw _))
  · refine (sum_mul_le_sqrt_mul_sqrt D (fun _ => 1) z).trans ?_
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (block_energy hb hx hy le_rfl hc))
      (sqrt_nonneg _)

theorem one_block (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Ico N (N+H), ∀ j ∈ Ico N (N+H), i < j →
      ‖correlation D f i j‖ ≤ X * √((j:ℝ)-i) + Y / √((j:ℝ)-i)) :
    ‖bilinear D N (N+H) a b w f‖ ≤
      blockCost D H X Y + H * rowJumps D w N (N+H) := by
  let Z := ∑ d ∈ D, a d * w (d*N) * (∑ n ∈ Ico N (N+H), term f b d n)
  have ht : ‖Z‖ ≤ blockCost D H X Y := frozen_bound ha hb hw hx hy hc
  let A := bilinear D N (N+H) a b w f
  have hh : ‖A‖ ≤ ‖Z‖ + ‖A-Z‖ := by
    simpa using norm_add_le Z (A-Z)
  refine hh.trans (add_le_add ht ?_)
  unfold A
  unfold Z bilinear rowJumps
  rw [← sum_sub_distrib,mul_sum]
  refine norm_sum_le_of_le _ fun d _ => ?_
  rw [mul_sum,← sum_sub_distrib]
  let J := jumps (fun n => w (d*n)) (Ico N (N+H))
  refine (norm_sum_le_of_le _ (n := fun _ => J) ?_).trans ?_
  · intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,term,norm_mul,norm_wave,mul_one]
    exact (mul_le_of_le_one_right (by positivity) (hb n)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ha d)).trans
        (jump_interval (fun i => w (d*i)) hl hu.le))
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]

theorem many_blocks (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hc : ∀ i ∈ Ico N (N+B*H), ∀ j ∈ Ico N (N+B*H), i < j → j-i ≤ H →
      ‖correlation D f i j‖ ≤ X * √((j:ℝ)-i) + Y / √((j:ℝ)-i)) :
    ‖bilinear D N (N+B*H) a b w f‖ ≤
      B * blockCost D H X Y + H * rowJumps D w N (N+B*H) := by
  induction B with
  | zero => simp [bilinear,rowJumps,jumps]
  | succ B ih =>
    rw [Nat.succ_mul,← Nat.add_assoc] at hc ⊢
    have hl : N ≤ N+B*H := by omega
    have hu : N+B*H ≤ N+B*H+H := by omega
    have hm := Ico_subset_Ico_right (a := N) hu
    have hn := Ico_subset_Ico_left (b := N+B*H+H) hl
    have ht := ih (fun i hi j hj => hc i (hm hi) j (hm hj))
    have hs := one_block ha hb hw hx hy (N := N+B*H) (H := H) (f := f) (D := D)
      (fun i hi j hj hij => hc i (hn hi) j (hn hj) hij
        (by have := (mem_Ico.mp hi).1; have := (mem_Ico.mp hj).2; omega))
    have he : bilinear D N (N+B*H+H) a b w f =
        bilinear D N (N+B*H) a b w f + bilinear D (N+B*H) (N+B*H+H) a b w f := by
      simp only [bilinear, ← sum_Ico_consecutive _ hl hu, sum_add_distrib]
    have hj : rowJumps D w N (N+B*H+H) =
        rowJumps D w N (N+B*H) + rowJumps D w (N+B*H) (N+B*H+H) := by
      simp only [rowJumps,jumps, ← sum_Ico_consecutive _ hl hu, sum_add_distrib]
    rw [he,hj,Nat.cast_add_one]
    refine (norm_add_le _ _).trans ((add_le_add ht hs).trans ?_)
    exact le_of_eq (by ring)

end MillsMeasure
