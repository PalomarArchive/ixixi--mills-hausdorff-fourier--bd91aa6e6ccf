module

public import MillsMeasure.Amplitude

/-! The actual low and middle frequency estimates, uniform in the depth.
A nonzero block first supplies the required logarithmic bound on m. -/
@[expose] public noncomputable section
open Real Filter MeasureTheory
namespace MillsMeasure

def frequency (n : ℕ) (ξ P : ℝ) := (1/(exponent n:ℝ))*ξ*edge (exponent n) P

theorem scale_or_zero {S : Set ℝ} (h : S ⊆ K) (hs : SchoenfeldInput)
    (j l : ℕ) :
    (exponent (j+1):ℝ) ≤ (3/log 2)*log (2*(↑(2^l:ℕ):ℝ)) ∨
      ∀ ξ, changeBlock S j l ξ = 0 := by
  by_cases he : ∃ i ∈ Finset.Ico (2^l:ℕ) (2*2^l), parent i ∈ labels S j
  · left
    obtain ⟨i,hi,ht⟩ := he
    have hu := (parent_scale h ht).trans
      (by exact_mod_cast (Finset.mem_Ico.mp hi).2.le : (i:ℝ) ≤ 2*↑(2^l:ℕ))
    have hl := log_le_log (by positivity) hu
    rw [log_pow] at hl
    rw [show exponent (j+1) = exponent j*3 from pow_succ 3 _,
      Nat.cast_mul,Nat.cast_ofNat,div_mul_eq_mul_div,le_div_iff₀ (log_pos (by norm_num))]
    linarith
  · right
    intro ξ
    rw [changeBlock,block_grid (step_self _) hs h,block_grid (step_previous _) hs h,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i hi => ?_
    have ht : parent i ∉ labels S j := fun ht => he ⟨i,hi,ht⟩
    have ht' : i ∉ labels S (j+1) := fun ht' => ht (previous_test h ht').1
    simp [mark_eq_zero ht,mark_eq_zero ht']

theorem moderate (hs : SchoenfeldInput) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ P : ℕ in atTop, ∀ l : ℕ, P = 2^l → ∀ (S : Set ℝ) (k : ℕ), Starts S k →
      ∀ j : ℕ, k ≤ j → ∀ ξ : ℝ, 0 ≤ ξ →
      frequency (j+1) ξ P ≤ (P:ℝ)^(1+δ) →
      ‖changeBlock S j l ξ‖ ≤
        18000000 * edge (exponent (j+1)) P * (P:ℝ)^(-δ+ε) := by
  obtain ⟨N,r⟩ := regular_exists hs
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hε' : 0 < ε/2 := by positivity
  filter_upwards [eventually_ge_atTop N,ht.eventually (eventually_R hε'),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 3),
    Phase.shifted_limit hs hε' (3/log 2)] with P hp hr hl hh l he S k h j hj ξ hξ hf
  have hP : 1 ≤ (P:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans (r.two.trans hp))
  have hP₀ := one_pos.trans_le hP
  have hed := edge_pos (exponent (j+1)) hP₀
  rcases scale_or_zero h.admissible.subset hs j l with hm | hz
  swap
  · rw [hz,norm_zero]; positivity
  rw [← he] at hm
  rw [block_difference r hs h hj (he ▸ hp),← he]
  let B := 18000000 * edge (exponent (j+1)) P * (P:ℝ)^(-δ+ε)
  suffices hv : ∀ v ∈ Set.Icc (0:ℝ) 1,
      ‖∑ i ∈ Finset.Ico P (2*P), sample S j i ξ v‖ ≤ B by
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun v => ∑ i ∈ Finset.Ico P (2*P), sample S j i ξ v)
      (fun v hv' => hv v (by rw [Set.uIoc_of_le zero_le_one] at hv'; exact Set.Ioc_subset_Icc_self hv'))
    simpa using hu
  intro v hv
  let s := tuned (j+1) ξ v
  have h₀ := exp_ge_one (j+1)
  have h₁ := one_pos.trans_le h₀
  have hpos : s.Positive := ⟨one_div_pos.mpr h₁,(div_le_one h₁).mpr h₀,hξ,hv.1,hv.2⟩
  have ha : 1/s.a ≤ 3/log 2 * log (2*P) := by simpa [s,tuned] using hm
  have hroot : (P:ℝ) = ((P:ℝ)^(1/180:ℝ))^180 := by rw [root_power hP₀.le]; norm_num
  have hpow : 2*P = 2^(l+1) := by rw [he,pow_succ']
  have hsum (u) (_ : P ≤ u) (hu : u ≤ 2*P) :
      ‖∑ i ∈ Finset.Ico P u, (mark S j (parent i) * osc (j+1) ξ (i+v)) *
          ((primeLog v i:ℂ)-1)‖ ≤ 2000000*(P:ℝ)^(1-δ+ε/2) := by
    rw [sample_prefix hu]
    exact hh (l+1) hpow s hpos ha hf _ (test_window
      (one_le_rpow hP (by norm_num)) hroot hu S j)
  refine (abel_bound (fun i => (amp j (j+1) (i+v):ℂ)) (by positivity) hsum).trans ?_
  have ha' := (amp_variation hP hl j hv.1 hv.2).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))
  refine (mul_le_mul_of_nonneg_right ha' (by positivity)).trans_eq ?_
  unfold B
  rw [show (1:ℝ)-δ+ε/2=1+(-δ+ε/2) by ring,rpow_add hP₀,rpow_one,
    show -δ+ε=ε/2+(-δ+ε/2) by ring,rpow_add hP₀ (ε/2) (-δ+ε/2)]
  field_simp
  ring

end MillsMeasure
