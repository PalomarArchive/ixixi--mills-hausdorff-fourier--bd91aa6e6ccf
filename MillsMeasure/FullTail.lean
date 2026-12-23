module

public import MillsMeasure.PrimeBranching
public import MillsMeasure.Prune

/-! A single tree contains every sufficiently large prime when c > 2. -/
@[expose] public noncomputable section
open Real Filter MillsRigidity
namespace MillsMeasure

theorem full_tail (hs : SchoenfeldInput) (hsc : ShortCount) {c : ℝ} (hc : 2 < c) :
    ∃ T : PrimeTree c, ∀ᶠ p : ℕ in atTop, p.Prime → p ∈ T.labels := by
  rcases le_total 3 c with h|h
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (powerChildren hsc h)
    refine ⟨⟨{p | N ≤ p ∧ Nat.Prime p},Nat.exists_infinite_primes N,fun _ hp => hp.2,
      16384*c,by linarith,?_⟩,?_⟩
    · intro p hp
      obtain ⟨S,hS,hc',hs'⟩ := hN p hp.1
      exact ⟨S,hS,hc',fun q hq => ⟨⟨hp.1.trans (hs' q hq).2.1,(hs' q hq).1⟩,(hs' q hq).2.2⟩⟩
    · filter_upwards [eventually_ge_atTop N] with p hp hpr using ⟨hp,hpr⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((rich_parents hs hc h).and
    (tendsto_natCast_atTop_atTop.eventually
      (Prune.dominates (by linarith : (0:ℝ) < c-1) (by norm_num : (0:ℝ) < 8))))
  refine ⟨⟨{p | N ≤ p ∧ Nat.Prime p},Nat.exists_infinite_primes N,fun _ hp => hp.2,
    8,by norm_num,?_⟩,?_⟩
  · intro p hp
    obtain ⟨hNp,hpr⟩ := hp
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
    have pp := zero_lt_one.trans hp1
    have lp := log_pos hp1
    obtain ⟨⟨S,hS,hq⟩,hbig⟩ := hN p hNp
    rw [Real.rpow_zero,mul_one] at hbig
    rw [mul_one] at hS
    refine ⟨S,?_,?_,?_⟩
    · by_contra! ha
      have hl : (S.card:ℝ) ≤ 1 := by exact_mod_cast (show S.card ≤ 1 by omega)
      nlinarith
    · rwa [rpow_def_of_pos pp,show log p*(c-1) = c*log p-log p by ring] at hS
    · intro q hq'
      obtain ⟨hr,hlo,_,hhi⟩ := hq q hq'
      have hpq := (self_le_rpow_of_one_le hp1.le (by linarith : 1 ≤ c)).trans hlo
      refine ⟨⟨hNp.trans (by exact_mod_cast hpq),hr⟩,?_,?_⟩
      · simpa only [log_rpow pp] using log_le_log (rpow_pos_of_pos pp c) hlo
      · have hp' : 0 < (p+1:ℝ) := by positivity
        simpa only [log_rpow hp'] using log_lt_log (by positivity) hhi
  · filter_upwards [eventually_ge_atTop N] with p hp hpr using ⟨hp,hpr⟩

end MillsMeasure
