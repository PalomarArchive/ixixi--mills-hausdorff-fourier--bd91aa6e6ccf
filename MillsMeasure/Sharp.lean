module

public import MillsMeasure.Regimes

/-! The constant-one interval bound. If a bad interval meets at most one
child, it passes its entire mass to that child. Iterating this would place
a fixed positive mass in cylinders of arbitrarily small diameter. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

variable {N p : ℕ} {a b d : ℝ}

private theorem gauge_nonneg (hab : a ≤ b) (hu : b-a ≤ exp (-1)) : 0 ≤ gauge (b-a) := by
  have hr := sub_nonneg.mpr hab
  simpa using gauge_mono (show (0:ℝ) ∈ Set.Icc 0 (exp (-1)) from ⟨le_rfl,(exp_pos _).le⟩)
    ⟨hr,hu⟩ hr

private theorem separate_early (hp : 2 ≤ p) (j : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b : ℝ, b-a ≤ δ → (hit (exponent j) p a b).card ≤ 1 := by
  let m := 3 * (exponent j : ℝ)
  have hm : 0 < m := by unfold m; linarith [exp_ge_one j]
  have hq (q) (hq : q ∈ children p) (r) (hr : r ∈ children p) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, q < r → δ < edge m (q+1) - edge m r := by
    by_cases h : q < r
    · have hq2 := hp.trans_lt (child_gt hq)
      obtain ⟨u,hu⟩ := (mem_children.mp hq).1.odd_of_ne_two hq2.ne'
      obtain ⟨v,hv⟩ := (mem_children.mp hr).1.odd_of_ne_two (hq2.trans h).ne'
      have hh : (q:ℝ)+1 < r := by exact_mod_cast (show q+1 < r by omega)
      have hpos : 0 < (q:ℝ)+1 := by positivity
      have he := edge_anti hm hpos (hpos.trans hh) hh
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (sub_pos.mpr he))] with δ hδ using fun _ => hδ
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ children p, ∀ r ∈ children p,
      q < r → δ < edge m (q+1) - edge m r :=
    (children p).eventually_all.mpr fun q h => (children p).eventually_all.mpr (hq q h)
  filter_upwards [hall] with δ hδ a b hu
  apply Finset.card_le_one.mpr
  intro q hq' r hr'
  obtain ⟨hc,ha,hb⟩ := Finset.mem_filter.mp hq'
  obtain ⟨hc',ha',hb'⟩ := Finset.mem_filter.mp hr'
  unfold m at hδ
  rcases lt_trichotomy q r with h | h | h
  · linarith [hδ q hc r hc' h]
  · exact h
  · linarith [hδ r hc' q hc h]

namespace Regular
variable (h : Regular N)
include h

theorem one_hit (hp : 2 ≤ p) (j : ℕ)
    (hpos : 0 < part j p a b) (hh : (hit (exponent j) p a b).card ≤ 1) :
    ∃ q ∈ children p, part j p a b = part (j+1) q a b := by
  rw [h.part_sum hp] at hpos ⊢
  have hne : (hit (exponent j) p a b).Nonempty := by
    by_contra! hn
    simp [hn] at hpos
  obtain ⟨q,he⟩ := Finset.card_eq_one.mp (le_antisymm hh (Finset.card_pos.mpr hne))
  exact ⟨q,hit_child (he.symm ▸ Finset.mem_singleton_self q),by rw [he, Finset.sum_singleton]⟩

theorem small_nodes {c : ℝ} (hc : 0 < c) :
    ∀ᶠ p : ℕ in atTop, ∀ (j : ℕ) (a b : ℝ), part j p a b < c := by
  have hi : Tendsto (fun p : ℕ => (p:ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with p hp
    exact inv_pos.mpr (by exact_mod_cast hp)
  have ht := inflation_tendsto.mul (gauge_tendsto_zero.comp hi)
  rw [one_mul] at ht
  filter_upwards [large_eventually N, ht.eventually (gt_mem_nhds hc),
    hi.eventually (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (exp_pos (-1))))] with p hp hh he j a b
  have hp0 := one_pos.trans (h.large hp.threshold)
  have hpos := R_pos (log_pos (h.large hp.threshold))
  have hw := width_pos (one_pos.trans_le (exp_ge_one j)) hp0
  have hl : width (exponent j) p ≤ (p:ℝ)⁻¹ := by
    rw [le_inv_comm₀ hw hp0]
    exact (log_le_log_iff hp0 (inv_pos.mpr hw)).mp
      (width_log_bounds (exp_ge_one _) (h.large hp.threshold)).1
  refine (h.part_le hp.threshold j a b).trans_lt (lt_of_le_of_lt ?_ hh)
  change _ ≤ inflation p * gauge (p:ℝ)⁻¹
  rw [gauge, inv_inv]
  exact mul_le_mul (exp_le_exp.mpr (by linarith [err_nonneg p])) (mul_le_mul_of_nonneg_right hl
    hpos.le) (mul_pos hw hpos).le (inflation_pos _).le

theorem large_interval (hs : SchoenfeldInput) (hd : 1 < d) :
    ∀ᶠ p : ℕ in atTop, ∀ j : ℕ, ∀ a b : ℝ, a ≤ b → b-a ≤ exp (-1) →
      part j p a b ≤ d^2 * gauge (b-a) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (h.two_hits hs hd)
  filter_upwards [eventually_ge_atTop P, eventually_ge_atTop 2] with p hp hp2 j a b hab hu
  by_contra! hbad
  have hpos := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (gauge_nonneg hab hu)) hbad
  have path (n : ℕ) : ∃ q : ℕ, p+n ≤ q ∧ part j p a b = part (j+n) q a b := by
    induction n with
    | zero => exact ⟨p,le_rfl,rfl⟩
    | succ n ih =>
      obtain ⟨q,hq,eq⟩ := ih
      have hh : (hit (exponent (j+n)) q a b).card ≤ 1 := by
        by_contra! ht
        exact hbad.not_ge (eq.le.trans (hP q (by omega) _ _ _ hab hu ht))
      obtain ⟨r,hr,he⟩ := h.one_hit (p := q) (by omega) (j+n) (hpos.trans_eq eq) hh
      exact ⟨r, Nat.succ_le_of_lt (hq.trans_lt (child_gt hr)), eq.trans he⟩
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h.small_nodes hpos)
  obtain ⟨q,hq,he⟩ := path k
  exact he.not_gt (hk q (by omega) _ a b)

theorem all_intervals (hs : SchoenfeldInput) (hd : 1 < d) (hp : 2 ≤ p) (j : ℕ) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b : ℝ, a ≤ b → b-a ≤ δ → part j p a b ≤ d^2 * gauge (b-a) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (h.large_interval hs hd)
  suffices ∀ n : ℕ, P ≤ p+n → ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b : ℝ, a ≤ b →
      b-a ≤ δ → part j p a b ≤ d^2 * gauge (b-a) from this P (Nat.le_add_left _ _)
  intro n
  induction n generalizing p j with
  | zero =>
    intro he
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (exp_pos (-1)))] with δ hδ a b hab hr
    exact hP p he j a b hab (hr.trans hδ)
  | succ n ih =>
    intro he
    have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ children p, ∀ a b : ℝ,
        a ≤ b → b-a ≤ δ → part (j+1) q a b ≤ d^2 * gauge (b-a) := by
      apply (children p).eventually_all.mpr
      intro q hq
      have := child_gt hq
      exact ih (by omega) (j+1) (by omega)
    filter_upwards [hh, separate_early hp j, eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (exp_pos (-1)))] with δ hδ hsep hsmall a b hab hr
    by_contra! hbad
    have hpos := lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (gauge_nonneg hab (hr.trans hsmall))) hbad
    obtain ⟨q,hq,heq⟩ := h.one_hit hp j hpos (hsep a b hr)
    exact hbad.not_ge (heq.le.trans (hδ q hq a b hab hr))

theorem sharp (hs : SchoenfeldInput) (hp : 2 ≤ p) (j : ℕ) : SharpBound (node j p) cost := by
  intro c hc hc'
  have hcr : 1 < c.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hc'.ne).mpr hc
  have hd : 1 < √c.toReal := by simpa using Real.sqrt_lt_sqrt zero_le_one hcr
  obtain ⟨δ,hδ,hbound⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (h.all_intervals hs hd hp j)).exists
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ, ENNReal.ofReal_lt_top, fun a b hab hr => ?_⟩
  have hr' := (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hr
  have he := ENNReal.ofReal_le_ofReal (hbound a b hab hr')
  rw [part, ENNReal.ofReal_toReal (measure_ne_top _ _), sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc'.ne] at he
  rw [cost, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  exact he

end Regular
end MillsMeasure
