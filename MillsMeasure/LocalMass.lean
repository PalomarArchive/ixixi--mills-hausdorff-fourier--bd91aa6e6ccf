module

public import MillsMeasure.LocalCount

/-! Quantitative bounds for the mass of part of a cylinder. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

def part (j p : ℕ) (a b : ℝ) := (node j p (Icc a b)).toReal

def inflation (p : ℝ) := exp (10 * err p)
theorem inflation_pos (p : ℝ) : 0 < inflation p := exp_pos _
theorem inflation_tendsto : Tendsto (fun p : ℕ => inflation p) atTop (𝓝 1) := by
  simpa [inflation] using (err_tendsto.const_mul 10).rexp

structure Large (N p : ℕ) : Prop where
  threshold : N ≤ p
  five : 5 ≤ p
  log_ge : 1 ≤ log p
  ratio : (p:ℝ)+1 ≤ p*(1+err p)
  error : loss p ≤ exp ((7/4) * log p)

theorem large_eventually (N : ℕ) : ∀ᶠ p in atTop, Large N p := by
  have ht : Tendsto (fun p : ℝ => log p ^ 2 / p) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 5,
    log_label_tendsto.eventually (eventually_ge_atTop 1),
    (ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds zero_lt_one),
    loss_small] with p hn hp hl ht' he
  refine ⟨hn,hp,hl,?_,he⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hh := (div_lt_iff₀ hp0).mp ht'
  rw [mul_add, mul_one, err, ← mul_div_assoc, mul_one]
  exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) _

theorem hit_subset {p : ℕ} {m a b : ℝ} : hit m p a b ⊆ children p := fun _ => hit_child

namespace Regular
variable {N p q : ℕ} (h : Regular N) {a b : ℝ}
include h

theorem part_sum (hp : 2 ≤ p) (j : ℕ) (a b : ℝ) :
    part j p a b = ∑ q ∈ hit (exponent j) p a b, part (j+1) q a b := by
  unfold part
  rw [h.node_apply hp, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  symm
  apply Finset.sum_subset hit_subset
  intro q hq hn
  have hp' := (mem_children.mp hq).1
  have he : node (j+1) q (Icc a b) = 0 := by
    apply measure_mono_null _ (ae_iff.mp (h.node_ae hp' (j+1)))
    intro x hx hx'
    change x ∈ cylinder (exponent (j+1)) q at hx'
    rw [exp_succ] at hx'
    exact hn (Finset.mem_filter.mpr ⟨hq,hx.1.trans hx'.2,hx'.1.le.trans hx.2⟩)
  rw [he, ENNReal.toReal_zero]

theorem part_clipped (hq : Nat.Prime q) (j : ℕ) (a b : ℝ) :
    part (j+1) q a b =
    part (j+1) q (max a (edge (3*(exponent j:ℝ)) (q+1))) (min b (edge (3*(exponent j:ℝ)) q)) := by
  unfold part
  congr 1
  apply measure_congr
  filter_upwards [h.node_ae hq (j+1)] with x hx
  rw [exp_succ] at hx
  simp only [mem_Icc, max_le_iff, le_min_iff, hx.1.le, hx.2, and_true]

theorem part_le (hp : N ≤ p) (j : ℕ) (a b : ℝ) : part j p a b ≤ upper (exponent j) p := by
  have ht := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (μ := node j p) (subset_univ (Icc a b)))
  rw [h.node_univ (h.two.trans hp), h.pathMass_eq (exp_ge_one _) hp,
    ENNReal.toReal_ofReal (h.mass_pos (exp_ge_one _) hp).le] at ht
  exact ht.trans (h.mass_bounds (exp_ge_one _) hp).2

theorem child_part (hp : Large N p) (hq : q ∈ children p) (j : ℕ) (a b : ℝ) :
    part (j+1) q a b ≤ inflation p * R (3*log p) * step (exponent j) p := by
  have hp1 := h.large hp.threshold
  have hp0 := one_pos.trans hp1
  have hpL := log_pos hp1
  have he := err_nonneg p
  have hw := width_pos (one_pos.trans_le (exp_ge_one j)) hp0
  have hr := R_pos hpL
  obtain ⟨-,hl,hu⟩ := mem_children.mp hq
  have hw' := (child_weight_bounds (exp_ge_one j) hp1 hp.log_ge
    (q := (q:ℝ)) (by exact_mod_cast hl.le) (by exact_mod_cast hu)
    (le_add_of_nonneg_right he) hp.ratio).2
  have hq' := h.contracts hp.threshold hq
  have hef : (1+err p)^9 ≤ exp (9 * err p) := by
    rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (err p)]) _
  refine (h.part_le (next hp.threshold hq) (j+1) a b).trans ?_
  rw [upper, exp_succ, gauge_triple hpL]
  calc
    _ ≤ exp (err p) * ((1 + err p)^5 * (weight (exponent j) p * (log p / (p:ℝ)^2))) :=
      mul_le_mul (exp_le_exp.mpr hq') hw'
        (weight_pos (by have := exp_ge_one j; linarith)
          (by exact_mod_cast (mem_children.mp hq).1.one_lt)).le (exp_pos _).le
    _ = exp (err p) * (1+err p)^9 * (3*log p*R (log p)) * step (exponent j) p := by
      unfold weight step
      field_simp
    _ ≤ _ := by
      have hs := step_pos (one_pos.trans_le (exp_ge_one j)) hp0
      have hi : inflation p = exp (err p) * exp (9 * err p) := by
        rw [inflation, ← exp_add]; congr 1; ring
      rw [hi]
      gcongr

theorem part_count (hp : Large N p) (j : ℕ) (a b : ℝ) :
    part j p a b ≤ (hit (exponent j) p a b).card *
      (inflation p * R (3*log p) * step (exponent j) p) := by
  rw [h.part_sum (h.two.trans hp.threshold), ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hq => h.child_part hp (hit_child hq) j a b

/-- Sharp density term and a uniform additive error for a subinterval,
including an interval that straddles a cylinder endpoint. -/
theorem part_density (hs : SchoenfeldInput) (hp : Large N p) (j : ℕ) (hab : a ≤ b) :
    part j p a b ≤ inflation p * R (log p) *
      (b-a + step (exponent j) p * loss p) := by
  have hp1 := h.large hp.threshold
  have hp0 := one_pos.trans hp1
  have hd := step_pos (one_pos.trans_le (exp_ge_one j)) hp0
  have hc := local_count hs hp.five (hit (exponent j) p a b) hit_subset
    (div_nonneg (sub_nonneg.mpr hab) hd.le)
    (fun _ hq _ hr => hit_diameter (exp_ge_one j) hp0 hp.ratio hab hq hr)
  have hl := log_pos hp1
  have hi := inflation_pos p
  have hr := R_pos hl
  refine (h.part_count hp j a b).trans ?_
  rw [gauge_triple hl]
  have ht := mul_le_mul_of_nonneg_right hc hd.le
  rw [add_mul, div_mul_cancel₀ _ hd.ne'] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show _ ≤ b-a+step (exponent j) p * loss p from ht.trans_eq (by ring))
    (mul_pos hi hr).le)
  exact le_of_eq (by ring)

end Regular
end MillsMeasure
