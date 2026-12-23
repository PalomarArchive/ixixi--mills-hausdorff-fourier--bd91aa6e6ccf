module

public import MillsMeasure.Prune

/-! A separate bound for parents lost only because of later generations. -/
@[expose] public noncomputable section
open Real Filter Finset MillsRigidity
open scoped Topology Classical
namespace MillsMeasure.Prune

variable {s u c B : ℝ}

/-- A smaller exponent suffices for parents rejected at a later step. -/
theorem secondary (hc : 1 < c) (hb : 0 < B) (hs : 0 < s) (ht : s < 1)
    (hu : c*s-u < c-1) (hpoor : Scarce c B s) :
    ∃ T : PrimeTree c, ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, N ≤ p ∧ p.Prime ∧ Good c B p ∧ p ∉ T.labels) →
      ∑ p ∈ S, mass u p ≤ D := by
  obtain ⟨T,hT⟩ := retained_tree hc hb hs ht hpoor
  obtain ⟨D,hD⟩ := hpoor
  have hd : 0 ≤ D := by simpa using hD ∅ (by simp)
  obtain ⟨K,hK⟩ := lost_bound hc hb hs ht hD
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hT.and (expand_to hb hs hu))
  refine ⟨T,D,hd,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop M] with N hNK hNM S hS
  obtain ⟨n,hn⟩ := stabilize c B S
  let R (p : ℕ) := (pool c p).filter (lost c B n)
  have hi : ∑ q ∈ S.biUnion R, mass s q ≤ 2*D := by
    apply hK n
    intro q hq
    obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hq
    obtain ⟨hm,hl⟩ := mem_filter.mp hr
    have hp' := hS p hp
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp'.2.1.one_lt.le
    have h2 := (self_le_rpow_of_one_le h1 hc.le).trans (member hm).2.1
    exact ⟨(hNK.trans hp'.1).trans (by exact_mod_cast h2),(member hm).1,hl⟩
  have hx : (S : Set ℕ).PairwiseDisjoint R := by
    intro p _ q _ hpq
    rcases hpq.lt_or_gt with h|h
    · exact (disjoint hc h).mono (filter_subset _ _) (filter_subset _ _)
    · exact (disjoint hc h).symm.mono (filter_subset _ _) (filter_subset _ _)
  rw [sum_biUnion hx] at hi
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans hi
  intro p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hS p hp
  obtain ⟨h₅,h₆⟩ := hM p (hNM.trans h₁)
  exact h₆ h₃ n (mono c n.le_succ (hn p hp (h₅ h₂ h₄)))

theorem tree_with_error (hc : 1 < c) (hb : 0 < B) {a D : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hD : 0 < D)
    (h : ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬Good c B p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
      (S.card:ℝ) ≤ D*Y^a*(log Y)^2)
    (hu : c*a-u < c-1) :
    ∃ T : PrimeTree c, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, N ≤ p ∧ p.Prime ∧ Good c B p ∧ p ∉ T.labels) →
      ∑ p ∈ S, mass u p ≤ K := by
  have cp := zero_lt_one.trans hc
  have hl : a < min 1 ((c-1+u)/c) :=
    lt_min ha' ((lt_div_iff₀ cp).mpr (by linarith))
  obtain ⟨s,hs,hss⟩ := exists_between hl
  have ht := hss.trans_le (min_le_left _ _)
  have hsu := (lt_div_iff₀ cp).mp (hss.trans_le (min_le_right _ _))
  obtain ⟨b,hb',hbs⟩ := exists_between hs
  apply secondary hc hb (ha.trans_lt hs) ht (by linarith)
  apply scarce_of_dyadic (ha.trans hb'.le) hbs hD
  have hlog : Tendsto (fun Y : ℝ => log Y ^ 2 / Y^(b-a)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hb')).tendsto_div_nhds_zero
  filter_upwards [h,eventually_gt_atTop (0:ℝ),hlog.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with Y hY hy hL S hS
  have hl' := (div_lt_iff₀ (rpow_pos_of_pos hy (b-a))).mp hL
  rw [one_mul] at hl'
  calc
    _ ≤ D*Y^a*(log Y)^2 := hY S hS
    _ ≤ D*Y^a*Y^(b-a) := by gcongr
    _ = _ := by rw [mul_assoc,← rpow_add hy,add_sub_cancel]

/-- Pruning preserves the order of the initial exception count. -/
theorem retained_count (hc : 1 < c) (hb : 0 < B) {a D : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (hD : 0 < D)
    (h : ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ ¬Good c B p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
      (S.card:ℝ) ≤ D*Y^a*(log Y)^2) :
    ∃ T : PrimeTree c, ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ∉ T.labels ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
      (S.card:ℝ) ≤ (D+1)*Y^a*(log Y)^2 := by
  obtain ⟨T,K,hK,hN⟩ := tree_with_error hc hb ha ha' hD h
    (show c*a-a < c-1 by nlinarith)
  obtain ⟨N,hN'⟩ := hN.exists
  refine ⟨T,?_⟩
  filter_upwards [h,eventually_ge_atTop (N:ℝ),eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (K*2^a+1))] with Y hY hNY hy hL S hS
  let R := S.filter (Good c B)
  have hR : R ⊆ S := filter_subset _ _
  have hmass := hN' R (by
    intro p hp
    obtain ⟨hpr,hnot,hp',_⟩ := hS p (hR hp)
    exact ⟨by exact_mod_cast hNY.trans hp',hpr,(mem_filter.mp hp).2,hnot⟩)
  have hcount : (R.card:ℝ) ≤ K*(2*Y)^a := by
    rw [← div_le_iff₀ (by positivity),div_eq_mul_inv,← Real.rpow_neg (by positivity),
      ← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum ?_).trans hmass
    intro p hp
    obtain ⟨_,_,hl,hr⟩ := hS p (hR hp)
    exact rpow_le_rpow_of_nonpos (hy.trans_le hl) hr.le (neg_nonpos.mpr ha)
  have hrest := hY (S \ R) (by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hpr,_,hl,hr⟩ := hS p hp
    exact ⟨hpr,fun h' => hn (mem_filter.mpr ⟨hp,h'⟩),hl,hr⟩)
  have he : ((S \ R).card:ℝ) + R.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hR
  rw [Real.mul_rpow (by norm_num) hy.le] at hcount
  have hh : K*2^a ≤ (log Y)^2 := by nlinarith [sq_nonneg (log Y - 1)]
  linarith only [he,hrest,hcount,mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hy a).le]

end MillsMeasure.Prune
