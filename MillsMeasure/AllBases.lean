module

public import MillsMeasure.Rigidity
public import MillsMeasure.Retained
public import MillsMeasure.FullTail
public import MillsMeasure.TreeDimension

@[expose] public section


/-! Full Hausdorff dimension at prescribed first primes. -/
open Filter Set MillsRigidity
namespace MillsMeasure

/-- The starting scale may depend on c. The implied constant does not. -/
theorem dimension_exceptions :
    ∃ D : ℝ, 0 < D ∧ ∀ {c : ℝ}, 1 < c → c ≤ 2 →
      ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ p ∈ S, p.Prime ∧ dimH (firstPrimeSection c p) < 1 ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
        (S.card:ℝ) ≤ D*Y^(2-c)*(Real.log Y)^2 := by
  obtain ⟨D,hD,h⟩ := integer_parents
  refine ⟨D+1,by positivity,?_⟩
  intro c hc h2
  have hbad := h hc h2
  obtain ⟨T,hT⟩ := Prune.retained_count hc (by norm_num : (0:ℝ) < 60)
    (sub_nonneg.mpr h2) (by linarith : 2-c < 1) hD (by
      filter_upwards [hbad] with Y hY S hS
      exact hY S fun p hp => (hS p hp).2)
  filter_upwards [hT] with Y hY S hS
  apply hY S
  intro p hp
  obtain ⟨hpr,hl,hp'⟩ := hS p hp
  exact ⟨hpr,fun hmem => hl.ne (firstPrimeSection_dim hc T hmem),hp'⟩

theorem dimension_tail {c : ℝ} (hc : 2 < c) :
    ∀ᶠ p : ℕ in atTop, p.Prime → dimH (firstPrimeSection c p) = 1 := by
  obtain ⟨T,hT⟩ := full_tail schoenfeld shortCount hc
  filter_upwards [hT] with p hp hpr
  exact firstPrimeSection_dim (by linarith) T (hp hpr)

theorem dimension_all {c : ℝ} (hc : 1 < c) : dimH (MillsRigidity.W c) = 1 := by
  obtain ⟨T⟩ := primeTree_gt_one hc
  obtain ⟨p,hp⟩ := T.root
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  rw [← firstPrimeSection_dim hc T hp]
  exact dimH_mono fun _ hx => hx.1

end MillsMeasure
