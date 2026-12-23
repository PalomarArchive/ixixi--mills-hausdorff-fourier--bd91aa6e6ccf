module

public import MillsMeasure.Shift

/-! The bilinear estimate with the phase and constants specified. -/
@[expose] public noncomputable section
open Finset Real
open scoped ComplexConjugate
namespace MillsMeasure

theorem scaled_second {f f' f'' : ℝ → ℝ} {m : ℕ} {T : ℝ}
    (hm : 0 < (m:ℝ)) (ht : 0 < T)
    (hd : ∀ x ∈ Set.Icc (m:ℝ) (2*m:ℕ), HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Set.Icc (m:ℝ) (2*m:ℕ), HasDerivAt f' (f'' x) x)
    (hk : ∀ x ∈ Set.Icc (m:ℝ) (2*m:ℕ), T / (16384*m^2) ≤ f'' x)
    (hb : ∀ x ∈ Set.Icc (m:ℝ) (2*m:ℕ), |f' x| ≤ 4*T/m) :
    ‖∑ i ∈ Ico m (2*m), wave (f i)‖ ≤ 8192 * √T + 2048 * m / √T := by
  have hs : 0 < √T := by positivity
  have he := sq_sqrt ht.le
  by_cases h : T / (16384*(m:ℝ)^2) ≤ 1
  · refine (second_derivative_test hd hd' hk (by positivity) hb (by positivity) h).trans_eq ?_
    have he' : 16384*(m:ℝ)^2 = (128*m:ℝ)^2 := by ring
    rw [he',sqrt_div ht.le,sqrt_sq (by positivity)]
    field_simp
    nlinarith
  · refine (sum_wave_trivial _ _).trans ?_
    rw [Nat.card_Ico,show 2*m-m=m by omega]
    have hh : (m:ℝ) ≤ √T := by
      have hz := (lt_div_iff₀ (by positivity)).mp (lt_of_not_ge h)
      nlinarith
    linarith [show 0 ≤ 2048 * (m:ℝ) / √T by positivity]

namespace Phase

def grid (s : Phase) (d n : ℕ) := s.value d n

namespace Box

variable {s : Phase} {P : ℝ} {m N : ℕ} (h : s.Box P m N)
include h

theorem pair {i j : ℕ} (hi : N ≤ i) (hj : j ≤ 3*N) (hij : i < j) :
    ‖correlation (Ico m (2*m)) s.grid i j‖ ≤
      (8192 * √(s.rate P N)) * √((j:ℝ)-i) + (2048 * m / √(s.rate P N)) / √((j:ℝ)-i) := by
  have hl : (N:ℝ) ≤ i := by exact_mod_cast hi
  have hu : (j:ℝ) ≤ 3 * N := by exact_mod_cast hj
  have ht : (i:ℝ) < j := by exact_mod_cast hij
  let T := s.rate P N * ((j:ℝ)-i)
  let g (x : ℝ) := s.value x i - s.value x j
  let g' (x : ℝ) := s.dx x i - s.dx x j
  let g'' (x : ℝ) := s.dxx x i - s.dxx x j
  have he : ‖correlation (Ico m (2*m)) s.grid i j‖ =
      ‖∑ d ∈ Ico m (2*m), wave (g d)‖ := by
    rw [← Complex.norm_conj,correlation,map_sum]
    exact congrArg _ (sum_congr rfl fun d _ => by rw [← wave_neg,neg_sub]; rfl)
  have hx {x : ℝ} (h' : x ∈ Set.Icc (m:ℝ) (2*m:ℕ)) :
      x ∈ Set.Icc (m:ℝ) (2*m) := by simpa using h'
  have hz {x : ℝ} (h' : x ∈ Set.Icc (m:ℝ) (2*m:ℕ)) :
      0 < x*i+s.v ∧ 0 < x*j+s.v :=
    ⟨h.toValid.shifted (h.domain (hx h') ⟨hl,ht.le.trans hu⟩).1,
      h.toValid.shifted (h.domain (hx h') ⟨hl.trans ht.le,hu⟩).1⟩
  rw [he]
  refine le_trans (scaled_second (f := g) (f' := g') (f'' := g'') h.mp
    (show 0 < T from mul_pos h.rate_pos (sub_pos.mpr ht))
    (fun x h' => (s.deriv_value (hz h').1).sub (s.deriv_value (hz h').2))
    (fun x h' => (s.deriv_dx (hz h').1).sub (s.deriv_dx (hz h').2))
    (fun x h' => (h.diff_bounds (hx h') hl hu ht.le).2)
    (fun x h' => (h.diff_bounds (hx h') hl hu ht.le).1)) ?_
  unfold T
  rw [sqrt_mul h.rate_pos.le,← mul_assoc]
  exact le_of_eq (by ring)

theorem typeII {a b w : ℕ → ℂ} {B H : ℕ} {V : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hv : jumps w (Ico 0 (6*m*N)) ≤ V) (hl : B*H ≤ 2*N) :
    ‖bilinear (Ico m (2*m)) N (N+B*H) a b w s.grid‖ ≤
      B * blockCost (Ico m (2*m)) H (8192 * √(s.rate P N)) (2048 * m / √(s.rate P N)) +
        H * ((m:ℝ) * V) := by
  refine (many_blocks ha hb hw (by positivity : 0 ≤ 8192 * √(s.rate P N))
    (by positivity : 0 ≤ 2048 * (m:ℝ) / √(s.rate P N))
    (fun i hi j hj hij _ =>
      h.pair (mem_Ico.mp hi).1 (by have := (mem_Ico.mp hj).2; omega) hij)).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold rowJumps
  refine (sum_le_card_nsmul _ _ V (fun d hd => (product_jumps w d N _).trans
    ((jumps_mono _ ?_).trans hv))).trans ?_
  · have hu : d*(N+B*H) ≤ 6*m*N :=
      (Nat.mul_le_mul (mem_Ico.mp hd).2.le (by omega : N+B*H ≤ 3*N)).trans_eq (by ring)
    exact Ico_subset_Ico (Nat.zero_le _) hu
  · rw [nsmul_eq_mul,Nat.card_Ico,show 2*m-m=m by omega]

end Box
end Phase
end MillsMeasure
