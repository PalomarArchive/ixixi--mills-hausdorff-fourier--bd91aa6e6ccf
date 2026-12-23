module

public import MillsMeasure.LocalMass

/-! Sharp control at the child scale by clipping and using the prime gaps. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

variable {N p q : ℕ} {m a b : ℝ}

theorem step_loss (hp : Large N p) (hm : 1 ≤ m) :
    step m p * loss p ≤ width m p * exp (-(1/4) * log p) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p from lt_of_lt_of_le (by decide) hp.five)
  have he : 1 ≤ 1 + err p := le_add_of_nonneg_right (err_nonneg _)
  have hw := width_pos (one_pos.trans_le hm) hp0
  have hl : 0 < loss p := loss_pos
  calc
    _ ≤ width m p / (p:ℝ)^2 * exp ((7/4) * log p) := by
      have hc : (p:ℝ)^2 ≤ 3*(p:ℝ)^2 * (1+err p)^4 := by
        exact (show (p:ℝ)^2 ≤ 3*(p:ℝ)^2 by nlinarith).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ he))
      unfold step
      have := hp.error
      gcongr
    _ = _ := by
      rw [show (7/4) * log p = (2:ℕ) * log p + (-(1/4)) * log p by push_cast; ring,
        exp_add, exp_nat_mul, exp_log hp0]
      field_simp

theorem hit_gap_budget (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hab : a ≤ b)
    (hc : 2 ≤ (hit m p a b).card) :
    (∑ q ∈ hit m p a b, (clipped m q a b + step m p / 2)) ≤ b-a := by
  have hd := step_pos (one_pos.trans_le hm)
    (show (0:ℝ) < p by exact_mod_cast (show 0 < p by omega))
  have h := clip_sum hm hp hs hab _ (Finset.Subset.refl (hit m p a b))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h ⊢
  have ht : (2:ℝ) ≤ (hit m p a b).card := by exact_mod_cast hc
  nlinarith

theorem small_factor : Tendsto (fun k : ℕ => exp (-(1/4) * log k)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (log_label_tendsto.const_mul_atTop_of_neg (by norm_num))

namespace Regular
variable (h : Regular N)
include h

theorem child_width_step (hp : Large N p) (hq : q ∈ children p) (hm : 1 ≤ m) :
    width (3*m) q ≤ 64 * step m p := by
  have hp0 := one_pos.trans (h.large hp.threshold)
  have hF : 1 ≤ 1 + err p := le_add_of_nonneg_right (err_nonneg _)
  have hF0 := one_pos.trans_le hF
  have hF2 : 1 + err p ≤ 2 := by
    have he : err p ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hp.log_ge)
    linarith
  obtain ⟨hq',h₁,h₂⟩ := mem_children.mp hq
  have hw := width_pos (show 0 < 3*m by linarith) (show 0 < (q:ℝ) by exact_mod_cast hq'.pos)
  have hs := step_pos (one_pos.trans_le hm) hp0
  have hu := (parent_child_width hm hp0 (q := (q:ℝ)) (by exact_mod_cast h₁.le)
    (by exact_mod_cast h₂)).1
  have hl : 3 * (p:ℝ)^4 / (p*(1+err p))^2 * width (3*m) q ≤ width m p :=
    le_trans (by have := hp.ratio; gcongr) hu
  calc
    _ ≤ (1+err p)^6 * step m p := by
      unfold step
      field_simp at hl ⊢
      linarith
    _ ≤ (2:ℝ)^6 * step m p := by gcongr
    _ = _ := by norm_num

theorem child_inflation (hp : Large N p) (hq : q ∈ children p) :
    inflation q * R (log q) ≤ inflation p * R (3*log p) := by
  have hp0 := one_pos.trans (h.large hp.threshold)
  have hL := hp.log_ge
  have he := err_nonneg p
  have hf : 0 < 1 + err p := by positivity
  have hs := hp.ratio
  obtain ⟨-,hl,hu⟩ := mem_children.mp hq
  have hlog : log ((p:ℝ)^3) = 3 * log p := by rw [log_pow]; norm_num
  have h₃ : 1 ≤ log ((p:ℝ)^3) := by rw [hlog]; linarith
  have ha := R_log_le (pow_pos hp0 _) h₃ (y := q) (by exact_mod_cast hl.le)
  rw [hlog] at ha
  have hq' : (q:ℝ) / (p:ℝ)^3 ≤ (1+err p)^3 := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact le_trans (by exact_mod_cast hu.le : (q:ℝ) ≤ ((p:ℝ)+1)^3) (by gcongr)
  have hr := R_pos (show 0 < 3*log p by linarith)
  have hf' : (1+err p)^3 ≤ exp (3 * err p) := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ hf.le (by linarith [add_one_le_exp (err p)]) _
  refine (mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_right
    (hq'.trans hf') hr.le)) (inflation_pos q).le).trans ?_
  rw [← mul_assoc, inflation, inflation, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by linarith [h.contracts hp.threshold hq])) hr.le

theorem part_near_child (hs : SchoenfeldInput) (hp : Large N p)
    (hc : ∀ q ∈ children p, Large N q ∧ exp (-(1/4)*log q) ≤ 1/128)
    (j : ℕ) (hab : a ≤ b) (hh : 2 ≤ (hit (exponent j) p a b).card) :
    part j p a b ≤ inflation p * R (3*log p) * (b-a) := by
  have hm := exp_ge_one j
  have hp0 := one_pos.trans (h.large hp.threshold)
  have hd := step_pos (one_pos.trans_le hm) hp0
  have hR := R_pos (show 0 < 3*log p by linarith [hp.log_ge])
  have hi := inflation_pos p
  rw [h.part_sum (h.two.trans hp.threshold)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hit_gap_budget hm (h.two.trans hp.threshold) hp.ratio hab hh) (mul_pos hi hR).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hqc := hit_child hq
  have hpr := (mem_children.mp hqc).1
  have hl := clip_nonneg hm hab hq
  have hw : step (exponent (j+1)) q * loss q ≤ step (exponent j) p / 2 := by
    refine (step_loss (hc q hqc).1 (exp_ge_one _)).trans ?_
    rw [exp_succ]
    exact (mul_le_mul (h.child_width_step hp hqc hm) (hc q hqc).2 (exp_pos _).le
      (by positivity)).trans_eq (by ring)
  rw [h.part_clipped hpr j]
  refine (h.part_density hs (hc q hqc).1 (j+1) (sub_nonneg.mp hl)).trans ?_
  have hd' := step_pos (one_pos.trans_le (exp_ge_one (j+1)))
    (show 0 < (q:ℝ) by exact_mod_cast hpr.pos)
  exact mul_le_mul (h.child_inflation hp hqc) (add_le_add_right hw _)
    (add_nonneg hl (mul_pos hd' loss_pos).le) (mul_pos hi hR).le

end Regular
end MillsMeasure
