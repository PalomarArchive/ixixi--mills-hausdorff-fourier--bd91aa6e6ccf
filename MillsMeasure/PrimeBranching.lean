module

public import MillsMeasure.PrimeEstimates
public import MillsRigidity.Pruning
public import MillsRigidity.Blocks

/-! The square-root error gives enough children at every large parent
for any fixed input base strictly greater than two. -/
@[expose] public noncomputable section
open Real Filter Set MillsRigidity
open scoped Topology
namespace MillsMeasure

theorem room_for_children {p c : ℝ} (hp : 0 < p) (hc : 1 ≤ c) :
    p^c + c*p^(c-1) ≤ (p+1)^c := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ 1/p by linarith [one_div_pos.mpr hp]) hc
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hp c).le
  rw [← mul_rpow hp.le (by positivity),show p*(1+1/p) = p+1 by field_simp] at H
  rw [Real.rpow_sub hp,Real.rpow_one]
  convert H using 1
  field_simp


private theorem error_margin {c : ℝ} (hc : 2 < c) :
    ∀ᶠ p : ℝ in atTop, 384 * p^(c/2) * (log p)^2 ≤ p^(c-1) := by
  let β := c/2 - 1
  have hb : 0 < β := by unfold β; linarith
  have ht : Tendsto (fun p : ℝ => log p ^ 2 / p^β) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 hb).tendsto_div_nhds_zero
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/384)),
    eventually_gt_atTop 0] with p h hp
  have he := mul_le_mul_of_nonneg_left
    (show 384*(log p)^2 ≤ p^β by linarith [(div_lt_iff₀ (rpow_pos_of_pos hp β)).mp h])
    (rpow_pos_of_pos hp (c/2)).le
  rw [← rpow_add hp,show c/2+β = c-1 by unfold β; ring] at he
  linarith

theorem rich_parents (hs : SchoenfeldInput) {c : ℝ} (hc : 2 < c) (hc' : c ≤ 3) :
    ∀ᶠ p : ℕ in atTop, Good c 1 p := by
  have ht : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (error_margin hc),ht.eventually (eventually_ge_atTop 100)]
    with p herr hp
  have hp1 : 1 < (p:ℝ) := by linarith
  have pp := zero_lt_one.trans hp1
  let P := (p:ℝ)^c
  let H := (p:ℝ)^(c-1)
  have hH : 1 < H := one_lt_rpow hp1 (by linarith)
  have hP : (p:ℝ) ≤ P := self_le_rpow_of_one_le hp1.le (by linarith)
  have hHP : H ≤ P := rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  have hroom : P + H + 1 < (p+1:ℝ)^c := by
    have h : P + c * H ≤ (p+1:ℝ)^c := room_for_children pp (by linarith)
    nlinarith
  have hlog : log (P+H) ≤ 4*log p := by
    have h := log_le_log (by linarith : 0 < P+H)
      (show P+H ≤ p * P by nlinarith)
    have hl := log_pos hp1
    unfold P at h ⊢
    rw [log_mul pp.ne' (rpow_pos_of_pos pp _).ne',log_rpow pp] at h
    nlinarith
  have hsq : √(P+H) ≤ 2 * (p:ℝ)^(c/2) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, ← Real.rpow_mul_natCast pp.le, show c/2 * (2:ℕ) = c by push_cast; ring]
    change P + H ≤ 2^2*P
    linarith
  let S := intervalPrimes P (P+H)
  have hP0 := pp.trans_le hP
  have hY : 1 < P + H := by linarith
  have hcount := (prime_count_bounds hs (by linarith : 366/5 ≤ P)
      (by linarith : P ≤ P+H)).1
  refine ⟨S,?_,?_⟩
  · have hlog0 := log_pos hY
    have h1 : 6 * √(P+H) * (log (P+H))^2 ≤ 6 * (2*(p:ℝ)^(c/2)) * (4*log p)^2 := by
      gcongr
    have h2 : S.card * log (P+H) ≤ S.card * (4*log p) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    change 384 * (p:ℝ)^(c/2) * log p ^ 2 ≤ H at herr
    change H ≤ _
    unfold S at *
    linarith only [h1,h2,(div_le_iff₀ hlog0).mp hcount,herr]
  · intro q hq
    obtain ⟨hu,hl⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hy,hpr⟩ := Nat.mem_primesLE.mp hu
    have hq1 : P < q := Nat.lt_of_floor_lt
      (lt_of_not_ge fun hle => hl (Nat.mem_primesLE.mpr ⟨hle,hpr⟩))
    have hq2 := (Nat.le_floor_iff (one_pos.trans hY).le).mp hy
    exact ⟨hpr,hq1.le,by linarith,by linarith⟩

theorem tree_gt_two (hs : SchoenfeldInput) (hsc : ShortCount) {c : ℝ} (hc : 2 < c) :
    Nonempty (PrimeTree c) := by
  rcases le_total 3 c with h|h
  · exact ⟨treeOfCount hsc h⟩
  apply treeFromBad (by linarith : 20/11 ≤ c) h (B := 1) (D := 1)
    zero_lt_one zero_lt_one _ hsc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rich_parents hs hc h)
  filter_upwards [eventually_ge_atTop (N:ℝ)] with Y hY S hbad
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (hbad p hp).2.2 (hN p (by exact_mod_cast hY.trans (hbad p hp).1))
  rw [hS, Finset.card_empty, Nat.cast_zero]
  have hy := (Nat.cast_nonneg N).trans hY
  positivity

end MillsMeasure
