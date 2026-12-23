module

public import MillsMeasure.Realization
public import MillsMeasure.CostError

/-! The cylinder estimate at fixed first label, with the dependence needed
for summing over all first labels. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory Metric
open scoped ENNReal Topology
namespace MillsMeasure

theorem label_ge_first {A : ℝ} (ha : A ∈ W₃) (j : ℕ) : label A 0 ≤ label A j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact ih.trans (child_gt (label_step ha j)).le

theorem label_scale {A : ℝ} (ha : A ∈ W₃) (j : ℕ) :
    log (label A j) ≤ (exponent j : ℝ) * log A ∧
    (exponent j : ℝ) * log A ≤ log ((label A j : ℝ)+1) := by
  have hx := one_pos.trans ha.1
  have ht : 0 < (label A j : ℝ) := by exact_mod_cast (ha.2 j).pos
  rw [← log_pow]
  exact ⟨log_le_log ht (Nat.floor_le (pow_nonneg hx.le _)),
    log_le_log (pow_pos hx _) (Nat.lt_floor_add_one _).le⟩

theorem label_domain {A : ℝ} (ha : A ∈ W₃) (j : ℕ) (hl : 1 ≤ log (label A j)) :
    (exponent j : ℝ) ≤ 20 * log (label A j) ∧
    log (label A j) / exponent j ≤ log ((label A 0 : ℝ)+1) ∧
    log ((label A 0 : ℝ)+1) ≤ log (label A j)+1 := by
  have hm := one_pos.trans_le (exp_ge_one j)
  have ht : 1 < (label A j : ℝ) := by exact_mod_cast (ha.2 j).one_lt
  have ht0 := one_pos.trans ht
  have hi := log_le_log (show (0:ℝ) < label A j + 1 by positivity)
    (show (label A j : ℝ)+1 ≤ (label A j : ℝ)*2 by linarith)
  rw [log_mul ht0.ne' (by norm_num)] at hi
  have htwo := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  obtain ⟨h₁,h₂⟩ := label_scale ha 0
  norm_num [exponent] at h₁ h₂
  have hA : 1/6 ≤ log A := by
    have hlow := log_le_log (show (0:ℝ) < 2 by norm_num)
      (show (2:ℝ) ≤ label A 0 by exact_mod_cast (ha.2 0).two_le)
    linarith [log_two_gt_d9]
  obtain ⟨ha',hb'⟩ := label_scale ha j
  refine ⟨?_, (div_le_iff₀ hm).mpr ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hA hm.le]
  · rw [mul_comm]
    exact ha'.trans (mul_le_mul_of_nonneg_left (by linarith) hm.le)
  · have hle : (label A 0 : ℝ)+1 ≤ (label A j : ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (label_ge_first ha j) 1
    exact (log_le_log (by positivity) hle).trans (by linarith)

theorem actual_label (p : Root) {n : ℕ} (q : labels (firstSection p) n) :
    ∃ A ∈ W₃, p.val = label A 0 ∧ q.val = label A n := by
  obtain ⟨_, ⟨⟨A,ha,rfl⟩, he⟩,hc⟩ := q.property.2
  exact ⟨A,ha, ((mem_cylinder_iff (one_pos.trans ha.1) p.property.1 0).mp he).symm,
    ((mem_cylinder_iff (one_pos.trans ha.1) q.property.1 n).mp hc).symm⟩

theorem log_label_tendsto : Tendsto (fun p : ℕ => log p) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

namespace Regular
variable {N : ℕ} (h : Regular N)
include h

theorem cell_cost_ratio (p : Root) {n : ℕ} (q : labels (firstSection p) n)
    (hq : N ≤ q.val) (hl : 1 ≤ log q.val) :
    cost (ediam (cell (firstSection p) n q)) ≤
      ENNReal.ofReal (exp (rho (log q.val) * (1 + log ((p.val : ℝ)+1)))) *
        node 0 p.val (cell (firstSection p) n q) := by
  have hd : (exponent n : ℝ) ≤ 20 * log q.val ∧
      log q.val / exponent n ≤ log ((p.val : ℝ)+1) ∧
      log ((p.val : ℝ)+1) ≤ log q.val + 1 := by
    obtain ⟨A,ha,he,he'⟩ := actual_label p q
    rw [he,he']
    exact label_domain ha n (he' ▸ hl)
  have hp := h.large hq
  rw [h.node_cell_mass, h.pathMass_eq (exp_ge_one n) hq, ← ENNReal.ofReal_mul (exp_pos _).le]
  unfold cell
  rw [cost_cylinder (one_pos.trans_le (exp_ge_one n)) (one_pos.trans hp)]
  exact ENNReal.ofReal_le_ofReal ((cost_error rfl (exp_ge_one n) hp hl hd.1 hd.2.1 hd.2.2).trans
    (mul_le_mul_of_nonneg_left (h.mass_bounds (exp_ge_one n) hq).1 (exp_pos _).le))

theorem cylinderBound (p : Root) : CylinderBound (node 0 p.val) (firstSection p) := by
  intro c hc hc'
  have ht : Tendsto (fun k : ℕ =>
      ENNReal.ofReal (exp (rho (log k) * (1 + log ((p.val : ℝ)+1))))) atTop (𝓝 1) := by
    simpa using ENNReal.tendsto_ofReal (((rho_tendsto.comp log_label_tendsto).mul_const
      (1 + log ((p.val : ℝ)+1))).rexp)
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((ht.eventually (gt_mem_nhds hc)).and
    ((eventually_ge_atTop N).and (log_label_tendsto.eventually (eventually_ge_atTop 1))))
  filter_upwards [eventually_ge_atTop k] with n hn q
  have hq : k ≤ q.val := by
    obtain ⟨A,ha,-,e⟩ := actual_label p q
    rw [e]
    exact hn.trans ((Nat.le_add_right n 2).trans (label_large ha _))
  obtain ⟨hu,hn',hl⟩ := hk q.val hq
  exact (h.cell_cost_ratio p q hn' hl).trans (mul_le_mul_left hu.le _)

end Regular
end MillsMeasure
