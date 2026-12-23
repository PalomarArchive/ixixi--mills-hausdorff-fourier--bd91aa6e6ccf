module

public import MillsMeasure.Subpower

/-! The estimate for an arbitrary real lower endpoint X. Enlarge the
convolution grid while keeping the true scale of the phase and weight. -/
@[expose] public noncomputable section
open Filter Real Finset
open scoped ArithmeticFunction ComplexConjugate
namespace MillsMeasure

theorem eventually_middle_real (C : ℝ) :
    ∀ᶠ P : ℝ in atTop, ∀ s : Phase,
      0 < s.a → s.a ≤ 1 → 0 < s.ξ → 0 ≤ s.v → s.v ≤ 1 →
      1/s.a ≤ C*log (2*P) →
      (P:ℝ)^(1/2-δ) ≤ s.size P → s.size P ≤ (P:ℝ)^(1+δ) →
      s.Middle ((P:ℝ)^(1/180:ℝ)) := by
  filter_upwards [eventually_log_power (16*C) (by norm_num : (0:ℝ)<1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/180)).eventually
      (eventually_ge_atTop 128), eventually_gt_atTop 0] with P hp hb hp' s ha ha' hf hv hv' hm hl hu
  have hP : 0 < (P:ℝ) := by positivity
  have he : ((P:ℝ)^(1/180:ℝ))^180 = P := by rw [root_power hP.le]; norm_num
  change 16*C * log (2*P) ≤ (P:ℝ)^(1:ℝ) at hp
  rw [rpow_one] at hp
  have hc : 16 ≤ s.a*P := by
    rw [mul_comm,← div_le_iff₀ ha,show 16/s.a = 16*(1/s.a) by ring]
    linarith
  refine ⟨by rw [he]; exact ⟨hP,ha,ha',hf,hv,hv',hc⟩,hb,?_,?_⟩
  · rw [he,root_power hP.le]
    convert hl using 2
    norm_num [δ]
  · rw [he,root_power hP.le]
    convert hu using 2
    norm_num [δ]

def realPrimeWave (s : Phase) (X : ℝ) (w : ℕ → ℂ) :=
  ∑ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, (Λ i:ℂ) * s.kernel w i

theorem real_mangoldt {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Phase,
      0 < s.a → s.a ≤ 1 → 0 < s.ξ → 0 ≤ s.v → s.v ≤ 1 →
      1/s.a ≤ C*log (2*X) →
      X^(1/2-δ) ≤ s.size X → s.size X ≤ X^(1+δ) →
      ∀ (w : ℕ → ℂ) (L : ℝ), RealWindow w X (X^(1/180:ℝ)) L →
        ‖realPrimeWave s X w‖ ≤ L*X^(1-δ+ε) := by
  let r := ε/6
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [eventually_middle_real C, eventually_ge_atTop 1,
    eventually_log_power C hr,eventually_log_power 2 hr,
    eventually_log_power (2/log 2) hr, all_divisors hr,
    (tendsto_rpow_atTop hr).eventually (eventually_ge_atTop 1000000)] with
    X hm hx hc hl hk hd hA s ha ha' hf hv hv' hs hF hF' w L hw
  have hX := one_pos.trans_le hx
  have h := hm s ha ha' hf hv hv' hs hF hF'
  let A := X^r
  change 1000000 ≤ A at hA
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ)<2)
  let P : ℕ := 2^(n+1)
  have hp : X ≤ P := by simpa [P] using h₂.le
  have hp' : (P:ℝ) ≤ 2*X := by
    unfold P
    push_cast
    rw [pow_succ']
    gcongr
  have he : 2*P = 2^(n+2) := (pow_succ' 2 (n+1)).symm
  have hlog : log (2*(P:ℝ)) ≤ 2*log (2*X) := by
    have ht := log_le_log (show (0:ℝ) < 2*P from mul_pos (by norm_num) (hX.trans_le hp))
      (show 2*(P:ℝ) ≤ (2*X)^2 by nlinarith)
    simpa [log_pow] using ht
  have hk' : (↑(n+2):ℝ) ≤ A := by
    have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
    have hke : 2*(P:ℝ) = 2^(n+2) := by exact_mod_cast he
    rw [hke,log_pow] at hlog
    rw [div_mul_eq_mul_div,div_le_iff₀ h₂] at hk
    exact le_of_mul_le_mul_right (hlog.trans hk) h₂
  have he' : X = (X^(1/180:ℝ))^180 := by rw [root_power hX.le]; norm_num
  have hw' : RealWindow w ((X^(1/180:ℝ))^180) (X^(1/180:ℝ)) L := by rwa [← he']
  have hu := h.weighted_mangoldt (he'.ge.trans hp) he hw' (by linarith : 1 ≤ A)
    (hlog.trans hl) (fun i hi => hd i ((by exact_mod_cast hi.le : (i:ℝ) ≤ 2*P).trans (by linarith)))
  rw [← he'] at hu
  have eq : realPrimeWave s X w =
      ∑ i ∈ Ico ⌈X⌉₊ (2*P), (Λ i:ℂ) * s.kernel w i := by
    have hsub : ⌈2*X⌉₊ ≤ 2*P := Nat.ceil_le.mpr (by push_cast; linarith)
    refine sum_subset (Ico_subset_Ico_right hsub) fun i hi hn => ?_
    have hz : w i = 0 := by
      by_contra hh
      exact hn (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,Nat.lt_ceil.mpr (hw.support i hh).2⟩)
    simp [Phase.kernel,hz]
  rw [eq]
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (loss_bound hw.one hA ha (hs.trans hc) (Nat.cast_nonneg _) hk') (by positivity)).trans_eq ?_)
  rw [root_power hX.le,mul_assoc]
  unfold A
  rw [← rpow_mul_natCast hX.le,← rpow_add hX]
  congr 2
  unfold r δ
  push_cast
  ring

theorem eventually_middle (C : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ s : Phase,
      0 < s.a → s.a ≤ 1 → 0 < s.ξ → 0 ≤ s.v → s.v ≤ 1 →
      1/s.a ≤ C*log (2*P) →
      (P:ℝ)^(1/2-δ) ≤ s.size P → s.size P ≤ (P:ℝ)^(1+δ) →
      s.Middle ((P:ℝ)^(1/180:ℝ)) := by
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_middle_real C)

/-- A uniform threshold independent of k, L, the shift and the frequency.
To use a subinterval, extend its weight by zero at both ends. -/
theorem dyadic_mangoldt {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ k : ℕ, 2*P = 2^k → ∀ s : Phase,
      0 < s.a → s.a ≤ 1 → 0 < s.ξ → 0 ≤ s.v → s.v ≤ 1 →
      1/s.a ≤ C*log (2*P) →
      (P:ℝ)^(1/2-δ) ≤ s.size P → s.size P ≤ (P:ℝ)^(1+δ) →
      ∀ (w : ℕ → ℂ) (L : ℝ), Window w P ((P:ℝ)^(1/180:ℝ)) L →
        ‖primeWave s P w‖ ≤ L*(P:ℝ)^(1-δ+ε) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (real_mangoldt hε C)] with P h _ _ s ha ha' hf hv hv' hs hF hF' w L hw
  have hw' : RealWindow w P ((P:ℝ)^(1/180:ℝ)) L := by
    refine ⟨hw.norm,fun i hi => ?_,hw.cost,hw.one⟩
    obtain ⟨ha,hb⟩ := Finset.mem_Ico.mp (hw.support i hi)
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩
  have hu := h s ha ha' hf hv hv' hs hF hF' w L hw'
  have he : ⌈2*(P:ℝ)⌉₊ = 2*P := by
    rw [show (2:ℝ)*P = ↑(2*P:ℕ) by push_cast; rfl,Nat.ceil_natCast]
  simpa only [realPrimeWave,primeWave,he,Nat.ceil_natCast] using hu

end MillsMeasure
