module

public import MillsMeasure.BlockSaving
public import MillsMeasure.DivisorBound

/-! Dirichlet convolutions on the product grid, localized by the weight. -/
@[expose] public noncomputable section
open Finset Real
namespace MillsMeasure

structure Window (w : ℕ → ℂ) (P : ℕ) (Z L : ℝ) : Prop where
  norm : ∀ i, ‖w i‖ ≤ 1
  support : ∀ i, w i ≠ 0 → i ∈ Ico P (2*P)
  cost : ∀ i, 1 + jumps w (Ico 0 i) ≤ L*Z^60
  one : 1 ≤ L

/-- Here X is the true lower endpoint. The dyadic grid used to sum
convolutions may be larger than [X,2X). -/
structure RealWindow (w : ℕ → ℂ) (X Z L : ℝ) : Prop where
  norm : ∀ i, ‖w i‖ ≤ 1
  support : ∀ i, w i ≠ 0 → (i:ℝ) ∈ Set.Ico X (2*X)
  cost : ∀ i, 1 + jumps w (Ico 0 i) ≤ L*Z^60
  one : 1 ≤ L

def Phase.kernel (s : Phase) (w : ℕ → ℂ) (i : ℕ) := w i * wave (s.value i 1)

def gridSum (s : Phase) (w : ℕ → ℂ) (a b : ArithmeticFunction ℝ)
    (D E : Finset ℕ) := ∑ d ∈ D, ∑ n ∈ E, (a d : ℂ) * b n * s.kernel w (d*n)

theorem grid_swap (s : Phase) (w : ℕ → ℂ) (a b : ArithmeticFunction ℝ) (D E : Finset ℕ) :
    gridSum s w a b D E = gridSum s w b a E D := by
  unfold gridSum
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [Nat.mul_comm, mul_comm (a j : ℂ)]

theorem grid_eq {P : ℕ} {Z L : ℝ} {w : ℕ → ℂ} (hP : Z^180 ≤ (P:ℝ)) (hw : RealWindow w (Z^180) Z L)
    (s : Phase) (a b : ArithmeticFunction ℝ) :
    (∑ i ∈ Ico ⌈Z^180⌉₊ (2*P), ((a*b) i : ℂ) * s.kernel w i) =
      gridSum s w a b (Ico 1 (2*P)) (Ico 1 (2*P)) := by
  let D := Ico 1 (2*P)
  let J := Ico ⌈Z^180⌉₊ (2*P)
  let S := (D ×ˢ D).filter fun p => p.1 * p.2 ∈ J
  let z (p : ℕ × ℕ) := (a p.1 : ℂ) * b p.2 * s.kernel w (p.1*p.2)
  have hS (p) (hp : p ∈ S) : p.1*p.2 ∈ J := (mem_filter.mp hp).2
  have he (i) (hi : i ∈ J) : S.filter (fun p => p.1*p.2 = i) = i.divisorsAntidiagonal := by
    ext ⟨d,n⟩
    simp only [S,mem_filter,mem_product,D,mem_Ico,Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨⟨⟨⟨hd,_⟩,⟨hn,_⟩⟩,_⟩,h⟩
      exact ⟨h,h ▸ (Nat.mul_pos hd hn).ne'⟩
    · rintro ⟨rfl,h⟩
      have hd := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
      have hn := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
      have ht := (mem_Ico.mp hi).2
      exact ⟨⟨⟨⟨hd,lt_of_le_of_lt (Nat.le_mul_of_pos_right d hn) ht⟩,
        ⟨hn,lt_of_le_of_lt (Nat.le_mul_of_pos_left n hd) ht⟩⟩,hi⟩,rfl⟩
  calc
    _ = ∑ p ∈ S, z p := by
      rw [← sum_fiberwise_of_maps_to hS]
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi,ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul]
      refine sum_congr rfl fun p hp => ?_
      unfold z
      rw [Complex.ofReal_mul,(Nat.mem_divisorsAntidiagonal.mp hp).1]
    _ = ∑ p ∈ D ×ˢ D, z p := by
      refine sum_subset (filter_subset _ _) fun p hp ht => ?_
      have h : w (p.1*p.2) = 0 := by
        by_contra h
        obtain ⟨h₁,h₂⟩ := hw.support _ h
        have hh : (↑(p.1*p.2):ℝ) < 2*P := h₂.trans_le (by gcongr)
        exact ht (mem_filter.mpr ⟨hp,mem_Ico.mpr ⟨Nat.ceil_le.mpr h₁,by exact_mod_cast hh⟩⟩)
      simp [z,Phase.kernel,h]
    _ = _ := sum_product _ _ _

theorem dyadic_grid {A : Type*} [AddCommMonoid A] (f : ℕ → A) (k : ℕ) :
    (∑ i ∈ Ico 1 (2^k), f i) =
      ∑ j ∈ range k, ∑ i ∈ Ico (2^j) (2*2^j), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,← ih,pow_succ',sum_Ico_consecutive]
    · exact one_le_pow₀ (by decide)
    · omega

theorem dyadic_double (s : Phase) (w : ℕ → ℂ) (a b : ArithmeticFunction ℝ)
    (k : ℕ) :
    gridSum s w a b (Ico 1 (2^k)) (Ico 1 (2^k)) =
      ∑ i ∈ range k, ∑ j ∈ range k,
        gridSum s w a b (Ico (2^i) (2*2^i)) (Ico (2^j) (2*2^j)) := by
  unfold gridSum
  rw [dyadic_grid]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range k)]
  exact sum_congr rfl fun d _ => dyadic_grid _ k

end MillsMeasure
