module

public import MillsMeasure.LongGrid

/-! Partial summation for the logarithmic weight and summation over the
short side of the two Type I convolutions. -/
@[expose] public noncomputable section
open Finset Real
open scoped ArithmeticFunction.zeta
namespace MillsMeasure

def SmoothFactor (b : ArithmeticFunction ℝ) (A : ℝ) (P : ℕ) : Prop :=
  ∀ l u : ℕ, 0 < l → l ≤ u → u ≤ 2*P →
    ‖(b u : ℂ)‖ + jumps (fun i => (b i : ℂ)) (Ico l u) ≤ 2*A

theorem log_smooth {A : ℝ} {P : ℕ} (h : log (2*P) ≤ A) :
    SmoothFactor ArithmeticFunction.log A P := by
  intro l u hl hlu hu
  have he : jumps (fun i => (ArithmeticFunction.log i : ℂ)) (Ico l u) =
      log u - log l := by
    rw [jumps,← sum_Ico_sub (fun i : ℕ => log i) hlu]
    refine sum_congr rfl fun i hi => ?_
    have ht := hl.trans_le (mem_Ico.mp hi).1
    rw [ArithmeticFunction.log_apply,ArithmeticFunction.log_apply,← Complex.ofReal_sub,
      Complex.norm_real,norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr
        (log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i)))]
  have ht := hl.trans_le hlu
  rw [he,ArithmeticFunction.log_apply,Complex.norm_real,norm_eq_abs,
    abs_of_nonneg (log_natCast_nonneg u)]
  linarith [(log_le_log (by positivity : 0 < (u:ℝ)) (by exact_mod_cast hu : (u:ℝ) ≤ 2*P)),
    log_natCast_nonneg l]

theorem zeta_smooth {A : ℝ} (P : ℕ) (h : 1 ≤ A) :
    SmoothFactor ζ A P := by
  intro l u hl hlu _
  have he : jumps (fun i => (((ζ : ArithmeticFunction ℝ) i) : ℂ)) (Ico l u) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have ht := hl.trans_le (mem_Ico.mp hi).1
    simp [ArithmeticFunction.natCoe_apply,ht.ne']
  rw [he]
  have ht := hl.trans_le hlu
  simp [ArithmeticFunction.natCoe_apply,ht.ne']
  linarith

theorem harmonic_grid (k : ℕ) :
    (∑ d ∈ Ico (1:ℕ) (2^k), (1:ℝ)/d) ≤ k := by
  rw [dyadic_grid]
  have h (i : ℕ) : (∑ d ∈ Ico (2^i:ℕ) (2*2^i), (1:ℝ)/d) ≤ 1 := by
    have hi : 0 < (2:ℕ)^i := by positivity
    refine (sum_le_card_nsmul _ _ (1/(2:ℝ)^i) fun d hd =>
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_Ico.mp hd).1)).trans ?_
    rw [Nat.card_Ico,show (2:ℕ)*2^i-2^i=2^i by omega,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by field_simp)
  simpa using (sum_le_sum (s := range k) (fun i _ => h i))

variable {s : Phase} {w : ℕ → ℂ} {a b : ArithmeticFunction ℝ} {Z L A : ℝ}
    {P d : ℕ}

def ShortFactor (a : ArithmeticFunction ℝ) (Z A : ℝ) (P : ℕ) : Prop :=
  ∀ i : ℕ, i < 2*P → |a i| ≤ A ∧ (a i ≠ 0 → (i:ℝ) ≤ Z^72)

namespace Phase.Middle

variable (h : s.Middle Z) (hp : Z^180 ≤ (P:ℝ)) (hw : RealWindow w (Z^180) Z L)
    (hA : 0 < A) (ha : ShortFactor a Z A P) (hb : SmoothFactor b A P)
include h hp hw hA hb

theorem short_row (hd : 1 ≤ d) (hd' : (d:ℝ) ≤ Z^72) :
    ‖∑ n ∈ Ico 1 (2*P), (b n : ℂ) * s.kernel w (d*n)‖ ≤
      400000*A*L*Z^175/d := by
  have hz := h.zpos
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hL := hw.one
  let M := Z^180/(d:ℝ)
  have he : M*d = Z^180 := div_mul_cancel₀ _ h₀.ne'
  have hm : Z^108 ≤ M := by
    apply le_of_mul_le_mul_right _ h₀
    rw [he]
    exact (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ Z^108)).trans_eq (by ring)
  have hm' := (one_le_pow₀ h.zone (n := 108)).trans hm
  let l := ⌈M⌉₊
  let u := ⌈2*M⌉₊
  have hl : 0 < l := Nat.ceil_pos.mpr (by linarith)
  have hu : u ≤ 2*P := by
    rw [Nat.ceil_le]
    push_cast
    exact mul_le_mul_of_nonneg_left ((div_le_self (by positivity) h₁).trans hp) (by norm_num)
  have hlu : l ≤ u := Nat.ceil_mono (by linarith)
  have he' (n : ℕ) (hn : w (d*n) ≠ 0) : n ∈ Ico l u := by
    obtain ⟨h₁,h₂⟩ := hw.support _ hn
    rw [mem_Ico,Nat.ceil_le,Nat.lt_ceil]
    unfold M
    rw [div_le_iff₀ h₀,← mul_div_assoc,lt_div_iff₀ h₀,mul_comm (n:ℝ)]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  let W (n) := w (d*n)
  have heq : (∑ n ∈ Ico 1 (2*P), (b n : ℂ) * s.kernel w (d*n)) =
      ∑ n ∈ Ico l u, (b n : ℂ) * (W n * wave (s.value n d)) := by
    refine (sum_subset (f := fun n => (b n:ℂ) * s.kernel w (d*n))
      (Ico_subset_Ico hl hu) (fun n _ hn => ?_)).symm.trans ?_
    · have hw₀ := not_not.mp (mt (he' n) hn)
      simp [kernel,hw₀]
    · exact sum_congr rfl fun n _ => by simp [kernel,W,value,mul_comm (n:ℝ)]
  have ht (i) (_ : l ≤ i) (hi : i ≤ u) :
      ‖∑ n ∈ Ico l i, W n * wave (s.value n d)‖ ≤ 200000*L*M/Z^5 := by
    have hu' : (u:ℝ) < 2*M+1 := Nat.ceil_lt_add_one (by linarith)
    have hi' : (i:ℝ) ≤ u := by exact_mod_cast hi
    refine h.typeI hm h₀ he (by have : M ≤ l := Nat.le_ceil M; linarith)
      (by linarith) (fun j => hw.norm _) hw.one ?_
    exact (add_le_add_right ((product_jumps w d l i).trans
      (jumps_mono _ (Ico_subset_Ico_left (Nat.zero_le _)))) _).trans (hw.cost (d*i))
  rw [heq]
  have hm₀ : 0 < M := by linarith
  have hL₀ : 0 < L := by linarith
  refine (abel_bound (fun n => (b n:ℂ)) (by positivity) ht).trans
    ((mul_le_mul_of_nonneg_right (hb l u hl hlu hu) (by positivity)).trans_eq ?_)
  unfold M
  field_simp
  norm_num

include ha in
theorem short_sum {k : ℕ} (hk : 2*P = 2^k) :
    ‖∑ i ∈ Ico ⌈Z^180⌉₊ (2*P), ((a*b) i : ℂ) * s.kernel w i‖ ≤
      k*(400000*A^2*L*Z^175) := by
  have hz := h.zpos
  have hL : 0 < L := by linarith [hw.one]
  let C := 400000*A^2*L*Z^175
  have hc : 0 < C := by unfold C; positivity
  rw [grid_eq hp hw,gridSum]
  refine (norm_sum_le_of_le _ (n := fun d : ℕ => (1:ℝ)/d*C) ?_).trans ?_
  · intro d hd
    obtain ⟨hd₀,hd₁⟩ := mem_Ico.mp hd
    obtain ⟨ht,hl⟩ := ha d hd₁
    by_cases he : a d = 0
    · simp [he]; positivity
    simp only [mul_assoc,← mul_sum]
    rw [norm_mul,Complex.norm_real,norm_eq_abs]
    refine (mul_le_mul ht (h.short_row hp hw hA hb hd₀ (hl he)) (norm_nonneg _)
      hA.le).trans_eq ?_
    unfold C
    ring
  · rw [← sum_mul,hk]
    exact mul_le_mul_of_nonneg_right (harmonic_grid _) hc.le

end Phase.Middle
end MillsMeasure
