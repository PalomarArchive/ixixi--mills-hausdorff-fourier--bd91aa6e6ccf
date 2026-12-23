module

public import MillsMeasure.Difference

/-! The variation of the Jacobian times the gauge factor is controlled
by the endpoint values of two oppositely monotone functions. -/
@[expose] public noncomputable section
open Real Finset Filter
open scoped Topology
namespace MillsMeasure

theorem eventually_R {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, R (log x) ≤ x^ε := by
  filter_upwards [tendsto_log_atTop.eventually (rho_tendsto.eventually (gt_mem_nhds hε)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with x ht hl hx
  have hl' := one_pos.trans_le hl
  have h₀ := log_nonneg hl
  have h₁ := (lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 3)).mpr exp_one_lt_three
  have h₂ : (log (log x))^2/(2*log 3) ≤ (log (log x))^2/2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  rw [← log_le_log_iff (R_pos hl') (by positivity),log_R hl',log_rpow hx]
  change rho (log x) < ε at ht
  rw [rho,div_lt_iff₀ hl'] at ht
  nlinarith

theorem jac_anti {m : ℝ} (hm : 0 < m) : AntitoneOn (jac m) (Set.Ioi 0) := by
  intro x hx y hy h
  exact div_le_div₀ (edge_pos _ hx).le ((edge_anti hm).antitoneOn hx hy h)
    (mul_pos hm hx) (mul_le_mul_of_nonneg_left h hm.le)

theorem opposite_variation {a b : ℕ → ℝ} {l u : ℕ} (h : l ≤ u)
    (ha : AntitoneOn a (Set.Icc l u)) (hb : MonotoneOn b (Set.Icc l u))
    (ha₀ : 0 ≤ a u) (hb₀ : 0 ≤ b l) :
    ‖(↑(a u*b u):ℂ)‖ + jumps (fun i => ↑(a i*b i)) (Ico l u) ≤ 3*a l*b u := by
  have hl := Set.left_mem_Icc.mpr h
  have hu := Set.right_mem_Icc.mpr h
  have ha' := ha hl hu h
  have hb' := hb hl hu h
  have ha₁ (i) (hi : i ∈ Icc l u) : ‖(a i:ℂ)‖ ≤ a l := by
    rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg (ha₀.trans (ha (mem_Icc.mp hi) hu (mem_Icc.mp hi).2))]
    exact ha hl (mem_Icc.mp hi) (mem_Icc.mp hi).1
  have hb₁ (i) (hi : i ∈ Icc l u) : ‖(b i:ℂ)‖ ≤ b u := by
    rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg (hb₀.trans (hb hl (mem_Icc.mp hi) (mem_Icc.mp hi).1))]
    exact hb (mem_Icc.mp hi) hu (mem_Icc.mp hi).2
  have hv₁ : jumps (fun i => (a i:ℂ)) (Ico l u) = a l - a u := by
    rw [jumps,← neg_sub (a u),← sum_Ico_sub a h,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (ha ⟨h₁,h₂.le⟩ ⟨by omega,h₂⟩ (Nat.le_succ i)))]
  have hv₂ : jumps (fun i => (b i:ℂ)) (Ico l u) = b u - b l := by
    rw [jumps,← sum_Ico_sub b h]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    rw [← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hb ⟨h₁,h₂.le⟩ ⟨by omega,h₂⟩ (Nat.le_succ i)))]
  have ht := jumps_product ha₁ hb₁
  rw [hv₁,hv₂] at ht
  rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg (mul_nonneg ha₀ (hb₀.trans hb'))]
  simp only [Complex.ofReal_mul]
  nlinarith

theorem lower_scale (j : ℕ) : (exponent j:ℝ)/exponent (j+1) = 1/3 := by
  have hm := one_pos.trans_le (exp_ge_one j)
  rw [show exponent (j+1) = exponent j*3 from pow_succ 3 _]
  push_cast
  field_simp

theorem amp_variation {P : ℕ} (hp : 1 ≤ (P:ℝ)) (hl : 3 ≤ log P)
    (j : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ‖(amp j (j+1) (↑(2*P:ℕ)+v):ℂ)‖ +
      jumps (fun i => (amp j (j+1) (i+v):ℂ)) (Ico P (2*P)) ≤
      9 * (edge (exponent (j+1)) P / P) * R (log P) := by
  let m : ℝ := exponent (j+1)
  have hm : 1 ≤ m := exp_ge_one _
  have h₀ := one_pos.trans_le hp
  have hm₀ := one_pos.trans_le hm
  let a (i : ℕ) := jac m (i+v)
  let b (i : ℕ) := R ((1/3:ℝ)*log (i+v))
  have ht (i : ℕ) (hi : P ≤ i) : (P:ℝ) ≤ i+v :=
    (Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right hv)
  have hb (i : ℕ) (hi : P ≤ i) : 1 ≤ (1/3:ℝ)*log (i+v) :=
    by linarith [log_le_log h₀ (ht _ hi)]
  have ha : AntitoneOn a (Set.Icc P (2*P)) := fun i hi k hk hik =>
    jac_anti hm₀ (h₀.trans_le (ht _ hi.1)) (h₀.trans_le (ht _ hk.1))
      (add_le_add_left (Nat.cast_le.mpr hik) _)
  have hb' : MonotoneOn b (Set.Icc P (2*P)) := fun i hi k _ hik =>
    R_mono (hb _ hi.1) (mul_le_mul_of_nonneg_left (log_le_log (h₀.trans_le (ht _ hi.1))
      (add_le_add_left (Nat.cast_le.mpr hik) _)) (by norm_num))
  have ha₀ : 0 ≤ a (2*P) := by
    have hu := h₀.trans_le (ht _ (by omega : P ≤ 2*P))
    exact div_nonneg (edge_pos _ hu).le (mul_pos hm₀ hu).le
  have hb₀ : 0 ≤ b P := (R_pos (one_pos.trans_le (hb _ le_rfl))).le
  have ha₁ : a P ≤ edge m P / P :=
    (jac_anti hm₀ h₀ (h₀.trans_le (ht _ le_rfl)) (ht _ le_rfl)).trans
      (div_le_div_of_nonneg_left (edge_pos _ h₀).le h₀ (le_mul_of_one_le_left h₀.le hm))
  have hb₁ : b (2*P) ≤ 3 * R (log P) := by
    have hu : (↑(2*P:ℕ):ℝ)+v ≤ 3*P := by push_cast; linarith
    have ht' := log_le_log (h₀.trans_le (ht (2*P) (by omega))) hu
    have hs := hb (2*P) (by omega)
    refine (R_mono hs (show 1/3*log (↑(2*P:ℕ)+v) ≤ log (3*P) by linarith)).trans ?_
    simpa only [mul_div_cancel_right₀ _ h₀.ne'] using R_log_le h₀
      (by linarith) (show (P:ℝ) ≤ 3*P by linarith)
  simp only [amp,lower_scale]
  refine (opposite_variation (by omega) ha hb' ha₀ hb₀).trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha₁ (by norm_num)) hb₁
    (hb₀.trans (hb' (Set.left_mem_Icc.mpr (by omega)) (Set.right_mem_Icc.mpr (by omega))
      (by omega))) (by have := edge_pos m h₀; positivity)).trans_eq (by unfold m; ring)

end MillsMeasure
