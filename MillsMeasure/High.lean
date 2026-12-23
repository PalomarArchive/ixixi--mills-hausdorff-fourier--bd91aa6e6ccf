module

public import MillsMeasure.Slope

/-! Absolute and high-frequency bounds for both stages on every block. -/
@[expose] public noncomputable section
open Set Real MeasureTheory
namespace MillsMeasure

def Compatible (j n : ℕ) (g : ℕ → ℕ) :=
  (n = j ∧ g = id) ∨ (n = j+1 ∧ g = parent)

variable {j n P i : ℕ} {g : ℕ → ℕ}

theorem Compatible.step (h : Compatible j n g) : StepLabel j n g := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact step_self _
  · exact step_previous _

theorem Compatible.ratio (h : Compatible j n g) :
    0 < (exponent j:ℝ)/exponent n ∧ (exponent j:ℝ)/exponent n ≤ 1 := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [div_self (one_pos.trans_le (exp_ge_one n)).ne']
    exact ⟨one_pos,le_rfl⟩
  · rw [lower_scale]
    norm_num

theorem Compatible.lower (h : Compatible j n g) (hi : 2 ≤ g i) :
    log 2 ≤ (exponent j:ℝ)/exponent n * log i := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [div_self (one_pos.trans_le (exp_ge_one n)).ne',one_mul]
    exact log_le_log (by norm_num) (by exact_mod_cast hi)
  · have ht := (Nat.pow_le_pow_left hi 3).trans (parent_le i)
    have hs := log_le_log (show (0:ℝ)<2^3 by norm_num) (by exact_mod_cast ht : (2:ℝ)^3 ≤ i)
    rw [log_pow] at hs
    rw [lower_scale]
    push_cast at hs
    linarith

theorem upper_argument (h : Compatible j n g) (hi : 0 < i) {x : ℝ}
    (hx : x ∈ Icc (edge (exponent n) ((i:ℝ)+1)) (edge (exponent n) i)) :
    (exponent j:ℝ)/exponent n * log i ≤ exponent j * log x⁻¹ ∧
      exponent j * log x⁻¹ ≤ log ((i:ℝ)+1) := by
  have hj := exp_ge_one j
  have hp : 0 < (i:ℝ) := by positivity
  have hx₀ := (edge_pos _ (show (0:ℝ) < i+1 by positivity)).trans_le hx.1
  have hl := log_le_log hx₀ hx.2
  have hu := log_le_log (edge_pos _ (show (0:ℝ) < i+1 by positivity)) hx.1
  rw [edge,log_rpow hp] at hl
  rw [edge,log_rpow (by positivity)] at hu
  rw [log_inv]
  constructor
  · convert mul_le_mul_of_nonneg_left (neg_le_neg hl) (Nat.cast_nonneg (α := ℝ) (exponent j))
      using 1
    ring
  · refine le_trans (b := (exponent j:ℝ)/exponent n * log ((i:ℝ)+1)) ?_
      (mul_le_of_le_one_left (log_nonneg (by linarith)) h.ratio.2)
    convert mul_le_mul_of_nonneg_left (neg_le_neg hu) (Nat.cast_nonneg (α := ℝ) (exponent j))
      using 1
    ring

theorem unit_size (h : Compatible j n g) (hi : 0 < i) (ht : 2 ≤ g i)
    (ξ : ℝ) : ‖unitIntegral j n i ξ‖ ≤
      R (log ((i:ℝ)+1)) * width (exponent n) i := by
  have hm := one_pos.trans_le (exp_ge_one n)
  have hp : 0 < (i:ℝ) := by positivity
  have hw := (edge_anti hm hp (by exact (show 0 < (i:ℝ)+1 by positivity)) (lt_add_one _)).le
  rw [unit_interval hi,width]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
    (congrArg (R (log ((i:ℝ)+1)) * ·) (abs_of_nonneg (sub_nonneg.mpr hw)))
  intro x hx
  rw [uIoc_of_le hw] at hx
  obtain ⟨hl,hu⟩ := upper_argument h hi (Ioc_subset_Icc_self hx)
  rw [norm_mul,norm_wave,mul_one,Complex.norm_real,norm_eq_abs,abs_of_nonneg (density_nonneg _ _)]
  exact R_increasing ((h.lower ht).trans hl) (((h.lower ht).trans hl).trans hu) hu

theorem block_estimates (h : Compatible j n g) {S : Set ℝ}
    (hs : SchoenfeldInput) (hS : S ⊆ K) (l : ℕ) (ξ : ℝ) :
    let p := (2:ℝ)^l
    ‖blockIntegral S j n l ξ‖ ≤ R (log (2*p)) * edge (exponent n) p ∧
    |ξ| * ‖blockIntegral S j n l ξ‖ ≤ 2*p*R (log (2*p)) := by
  let P := (2:ℕ)^l
  let m := (exponent n:ℝ)
  let B := R (log (2*P))
  have hp : 0 < (P:ℝ) := by unfold P; positivity
  have hp' : (1:ℝ) ≤ P := by unfold P; push_cast;exact one_le_pow₀ (by norm_num)
  have hm : 1 ≤ m := exp_ge_one _
  have hm₀ := one_pos.trans_le hm
  have hb : 0 < B := R_pos (log_pos (by linarith))
  have hed := edge_pos m hp
  let z (i : ℕ) := mark S j (g i) * unitIntegral j n i ξ
  have hz (i) (hi : i ∈ Finset.Ico P (2*P)) :
      ‖z i‖ ≤ B*(edge m P/P) ∧ |ξ| * ‖z i‖ ≤ 2*B := by
    by_cases hg : g i ∈ labels S j
    swap
    · simp only [z,mark_eq_zero hg,zero_mul,norm_zero,mul_zero]
      constructor <;> positivity
    have ht : 2 ≤ g i := (label_prime hS (⟨_,hg⟩ : labels S j)).two_le
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_Ico.mp hi
    have hi₀ : 0 < i := (by unfold P; positivity : 0 < P).trans_le hi₁
    have hi' : 0 < (i:ℝ) := by positivity
    have he : (P:ℝ) ≤ i := by exact_mod_cast hi₁
    have hu : (i:ℝ)+1 ≤ 2*P := by exact_mod_cast hi₂
    have hu' := log_le_log (by positivity : 0 < (i:ℝ)+1) hu
    have hl := h.lower ht
    have hlog : log 2 ≤ log ((i:ℝ)+1) := hl.trans
      ((mul_le_of_le_one_left (log_natCast_nonneg _) h.ratio.2).trans
        (log_le_log hi' (lt_add_one _).le))
    simp only [z,mark,hg,↓reduceIte,one_mul]
    constructor
    · refine (unit_size h hi₀ ht ξ).trans (mul_le_mul
        (R_increasing hlog (hlog.trans hu') hu') ?_ (width_pos hm₀ hi').le hb.le)
      exact (width_bounds hm₀ hi').2.trans (div_le_div₀ hed.le
        ((edge_anti hm₀).antitoneOn hp hi' he) hp
        (he.trans (le_mul_of_one_le_left hi'.le hm)))
    · refine (unit_parts hi₀ hl ξ).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have ht' := mul_le_mul_of_nonneg_left (log_le_log hi' (lt_add_one _).le) h.ratio.1.le
      have hh := (mul_le_of_le_one_left (log_nonneg (by linarith : 1 ≤ (i:ℝ)+1))
        h.ratio.2).trans hu'
      exact R_increasing (hl.trans ht') ((hl.trans ht').trans hh) hh
  have hsum : ‖∑ i ∈ Finset.Ico P (2*P), z i‖ ≤ ∑ i ∈ Finset.Ico P (2*P), ‖z i‖ :=
    norm_sum_le _ _
  dsimp only
  rw [block_grid h.step hs hS]
  have he : (2:ℝ)^l = P := by simp [P]
  rw [he]
  have hc : (Finset.Ico P (2*P)).card = P := by rw [Nat.card_Ico]; omega
  constructor
  · refine (hsum.trans (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (hz i hi).1))).trans_eq ?_
    rw [hc,nsmul_eq_mul]
    change (P:ℝ)*(B*(edge m P/P)) = B*edge m P
    field_simp
  · refine (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i hi => (hz i hi).2)).trans_eq ?_
    rw [hc,nsmul_eq_mul]
    change (P:ℝ)*(2*B) = 2*P*B
    ring

end MillsMeasure
