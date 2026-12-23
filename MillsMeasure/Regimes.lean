module

public import MillsMeasure.Scales

/-! The sharp estimate when an interval meets at least two children. -/
@[expose] public noncomputable section
open Real Filter
open scoped Topology
namespace MillsMeasure

variable {N p : ℕ} {a b d : ℝ}

theorem hit_pos {m : ℝ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hab : a ≤ b)
    (hc : 2 ≤ (hit m p a b).card) : 0 < b-a := by
  have hd := step_pos (one_pos.trans_le hm)
    (show (0:ℝ) < p by exact_mod_cast (show 0 < p by omega))
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (hit m p a b).card)
  refine lt_of_lt_of_le (Finset.sum_pos (fun r hr => add_pos_of_nonneg_of_pos
    (clip_nonneg hm hab hr) (half_pos hd)) ⟨q,hq⟩) (hit_gap_budget hm hp hs hab hc)

theorem parent_error {m r : ℝ} (hp : Large N p) (hm : 1 ≤ m) (hr : 0 < r)
    (ht : log r⁻¹ ≤ (11/10) * log p)
    (hd : exp (-(3/20) * log p) ≤ d-1) : step m p * loss p ≤ r * (d-1) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by have := hp.five; omega)
  have hp0 := one_pos.trans hp1
  have hh := (width_log_bounds hm hp1).1
  rw [log_inv] at hh ht
  have hw := width_pos (one_pos.trans_le hm) hp0
  refine (step_loss hp hm).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd hr.le))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hw.ne' (exp_pos _).ne', log_mul hr.ne' (exp_pos _).ne', log_exp, log_exp]
  linarith

namespace Regular
variable (h : Regular N)
include h

theorem part_mid (hp : Large N p) (j : ℕ) (hr : 0 < b-a)
    (hbig : 1 ≤ cutoff (log p))
    (hsieve : ∀ S : Finset ℕ, S ⊆ children p → ∀ H : ℝ, 0 < H → cutoff (log p) ≤ log H →
      (∀ q ∈ S, ∀ r ∈ S, (r:ℝ)-q ≤ H+1) → S.card * log H ≤ 18 * H)
    (hR : 18 * R (3*log p) ≤ cutoff (log p) * R (log (b-a)⁻¹))
    (ht : log (b-a)⁻¹ ≤ 3*log p - cutoff (log p)) :
    part j p a b ≤ inflation p * gauge (b-a) := by
  have hm := exp_ge_one j
  have hp1 := h.large hp.threshold
  have hp0 := one_pos.trans hp1
  have hd := step_pos (one_pos.trans_le hm) hp0
  let H := (b-a)/step (exponent j) p
  have hH : 0 < H := div_pos hr hd
  have ht' : cutoff (log p) ≤ log H := by
    unfold H
    linarith [scale_relation hm hp1 hr]
  have hc := hsieve (hit (exponent j) p a b) hit_subset H hH ht'
    (fun _ hq _ hr' => hit_diameter hm hp0 hp.ratio (sub_pos.mp hr).le hq hr')
  have hR' := R_pos (show 0 < 3*log p by linarith [hp.log_ge])
  have hi := inflation_pos p
  let k : ℝ := (hit (exponent j) p a b).card
  have hk : k * R (3*log p) ≤ H * R (log (b-a)⁻¹) := by
    apply (mul_le_mul_iff_right₀ (one_pos.trans_le hbig)).mp
    have hk' : k * cutoff (log p) ≤ 18*H :=
      (mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg _)).trans hc
    linarith [mul_le_mul_of_nonneg_right hk' hR'.le, mul_le_mul_of_nonneg_left hR hH.le]
  refine (h.part_count hp j a b).trans ?_
  change k * _ ≤ _
  calc
    _ = inflation p * (k * R (3*log p)) * step (exponent j) p := by ring
    _ ≤ inflation p * (H * R (log (b-a)⁻¹)) * step (exponent j) p := by gcongr
    _ = _ := by unfold H gauge; field_simp

theorem part_coarse (hp : Large N p) (j : ℕ) (hr : 0 < b-a)
    (hu : b-a ≤ exp (-1)) (ht : log (b-a)⁻¹ ≤ log p) :
    part j p a b ≤ inflation p * gauge (b-a) := by
  have hp1 := h.large hp.threshold
  have hp0 := one_pos.trans hp1
  have hm := exp_ge_one j
  have hw := width_pos (one_pos.trans_le hm) hp0
  have hx := R_pos (log_pos hp1)
  have he := err_nonneg p
  have hi : exp (9*err p) ≤ inflation p := exp_le_exp.mpr (by linarith)
  have hr' : (p:ℝ)⁻¹ ≤ b-a := by
    rw [inv_le_comm₀ hp0 hr]
    exact (log_le_log_iff (inv_pos.mpr hr) hp0).mp ht
  have hl : width (exponent j) p ≤ (p:ℝ)⁻¹ := by
    rw [le_inv_comm₀ hw hp0]
    exact (log_le_log_iff hp0 (inv_pos.mpr hw)).mp (width_log_bounds hm hp1).1
  refine (h.part_le hp.threshold j a b).trans ?_
  unfold upper weight
  apply mul_le_mul hi _ (by positivity) (inflation_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_right hl hx.le)
  have hg := gauge_mono ⟨(inv_pos.mpr hp0).le,hr'.trans hu⟩ ⟨hr.le,hu⟩ hr'
  simpa only [gauge, inv_inv] using hg

theorem two_hits (hs : SchoenfeldInput) (hd : 1 < d) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, ∀ a b : ℝ, a ≤ b → b-a ≤ exp (-1) →
      2 ≤ (hit (exponent j) p a b).card → part j p a b ≤ d^2 * gauge (b-a) := by
  obtain ⟨H₀,hh₀,hsv⟩ := sieve_count
  have hδ := log_pos hd
  have hl₀ := tendsto_log_atTop.comp log_label_tendsto
  have ht := cutoff_tendsto.comp log_label_tendsto
  have he : Tendsto (fun k : ℕ => exp (-(3/20)*log k)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (log_label_tendsto.const_mul_atTop_of_neg (by norm_num))
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((large_eventually N).and
    (small_factor.eventually (ge_mem_nhds (show (0:ℝ) < 1/128 by norm_num))))
  filter_upwards [eventually_ge_atTop Q, inflation_tendsto.eventually (ge_mem_nhds hd),
    he.eventually (ge_mem_nhds (sub_pos.mpr hd)), log_label_tendsto.eventually (eventually_gt_atTop 1),
    hl₀.eventually (eventually_ge_atTop 1), hl₀.eventually (eventually_ge_atTop (10 / log d)),
    ht.eventually (eventually_ge_atTop (max 1 (log H₀))),
    log_label_tendsto.eventually mid_R_eventually] with p hq hi herr hL hL' hlog hcut hmid
  have hp := (hQ p hq).1
  have hp0 := h.large hp.threshold
  have hf : ∀ q ∈ children p, Large N q ∧ exp (-(1/4)*log q) ≤ 1/128 :=
    fun q hc => hQ q (hq.trans (child_gt hc).le)
  have hlog' := (div_le_iff₀ hδ).mp hlog
  have hcut' := max_le_iff.mp hcut
  intro j a b hab hu hh
  have hr := hit_pos (exp_ge_one j) (h.two.trans hp.threshold) hp.ratio hab hh
  have hgr := gauge_pos hr (hu.trans_lt (exp_lt_one_iff.mpr (by norm_num)))
  have hdr := one_pos.trans hd
  have hpos := inflation_pos p
  have hcommon : inflation p * gauge (b-a) ≤ d^2 * gauge (b-a) :=
    mul_le_mul_of_nonneg_right (hi.trans (le_self_pow₀ hd.le (by decide))) hgr.le
  rcases le_total (log (b-a)⁻¹) (log p) with hpt | hpt
  · exact (h.part_coarse hp j hr hu hpt).trans hcommon
  have hR := R_pos ((log_pos hp0).trans_le hpt)
  rcases le_total (log (b-a)⁻¹) ((11/10)*log p) with ht₁ | ht₁
  · have hpa := parent_error hp (exp_ge_one j) hr ht₁ herr
    have hlen : b-a + step (exponent j) p * loss p ≤ d * (b-a) := by linarith
    refine (h.part_density hs hp j hab).trans ?_
    have hl := R_pos (log_pos hp0)
    have hstep := step_pos (one_pos.trans_le (exp_ge_one j)) (one_pos.trans hp0)
    have hls : 0 < loss p := loss_pos
    have hm := R_mono hp.log_ge hpt
    calc
      _ ≤ d * R (log (b-a)⁻¹) * (d * (b-a)) := by gcongr
      _ = _ := by unfold gauge; ring
  rcases le_total (3 * log p - cutoff (log p)) (log (b-a)⁻¹) with ht₂ | ht₂
  · have hnr := near_R (ε := log d) hL hL' (by rw [mul_comm]; exact hlog') hpt ht₂
    rw [exp_log hdr] at hnr
    refine (h.part_near_child hs hp hf j hab hh).trans ?_
    have h3 := R_pos (show 0 < 3*log p by linarith)
    calc
      _ ≤ d * (d * R (log (b-a)⁻¹)) * (b-a) := by gcongr
      _ = _ := by unfold gauge; ring
  · refine (h.part_mid hp j hr hcut'.1 ?_ (hmid _ ht₁) ht₂).trans hcommon
    intro S hS H hH0 hH hdiam
    exact hsv p S hS H ((log_le_log_iff (one_pos.trans_le hh₀) hH0).mp
      (hcut'.2.trans hH)) hdiam

end Regular
end MillsMeasure
