module

public import MillsMeasure.FD2

/-! Proposition 4.1 for weights of bounded discrete variation. Only the
variation inside the original interval is charged. The threshold absorbs
the two end jumps introduced by any truncation. -/
@[expose] public noncomputable section
open Real Filter Finset
open scoped ArithmeticFunction ComplexConjugate
namespace MillsMeasure

open Classical in
def changes (w : ℕ → ℂ) (X : ℝ) :=
  (Ico ⌈X⌉₊ (⌈2*X⌉₊-1)).filter fun i => w (i+1) ≠ w i

def crop (w : ℕ → ℂ) (l u i : ℕ) := if i ∈ Ico l u then w i else 0

/-- Include only edges whose two ends lie in the dyadic interval. -/
def variation (w : ℕ → ℂ) (X : ℝ) := jumps w (Ico ⌈X⌉₊ (⌈2*X⌉₊-1))

theorem crop_window {X L : ℝ} (hx : 1 ≤ X) (hL : 1 ≤ L) {w : ℕ → ℂ}
    (hw : ∀ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, ‖w i‖ ≤ 1)
    (hj : 1 + variation w X ≤ L*X^(1/3:ℝ))
    {l u : ℕ} (hl : ⌈X⌉₊ ≤ l) (hu : u ≤ ⌈2*X⌉₊) :
    RealWindow (crop w l u) X (X^(1/180:ℝ)) (3*L) := by
  have ht : Ico l u ⊆ Ico ⌈X⌉₊ ⌈2*X⌉₊ := Ico_subset_Ico hl hu
  have hn (i) : ‖crop w l u i‖ ≤ 1 := by
    by_cases h : i ∈ Ico l u
    · simpa [crop,h] using hw i (ht h)
    · simp [crop,h]
  refine ⟨hn,?_,?_,by linarith⟩
  · intro i hi
    have hh : i ∈ Ico l u := by by_contra h; simp [crop,h] at hi
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (ht hh)
    exact ⟨Nat.ceil_le.mp h₁,Nat.lt_ceil.mp h₂⟩
  · intro t
    let D := Ico ⌈X⌉₊ (⌈2*X⌉₊-1)
    have h (i : ℕ) : ‖crop w l u (i+1)-crop w l u i‖ ≤
        (if i ∈ D then ‖w (i+1)-w i‖ else 0) +
        (if i+1 = l then (1:ℝ) else 0) + (if i+1 = u then 1 else 0) := by
      have hv : 0 ≤ if i ∈ D then ‖w (i+1)-w i‖ else 0 := by split <;> positivity
      by_cases hi : i ∈ Ico l u
      · by_cases hi' : i+1 ∈ Ico l u
        · have hd : i ∈ D := by
            simp only [D,mem_Ico] at hi hi' ⊢
            omega
          simp only [crop,ite_eq_left hi,ite_eq_left hi',ite_eq_left hd]
          exact (le_add_of_nonneg_right (by split <;> norm_num)).trans
            (le_add_of_nonneg_right (by split <;> norm_num))
        · have he : i+1 = u := by simp only [mem_Ico] at hi hi'; omega
          rw [crop,ite_eq_right hi',crop,ite_eq_left hi,zero_sub,norm_neg,ite_eq_left he]
          exact (hw i (ht hi)).trans (le_add_of_nonneg_left
            (add_nonneg hv (by split <;> norm_num)))
      · by_cases hi' : i+1 ∈ Ico l u
        · have he : i+1 = l := by simp only [mem_Ico] at hi hi'; omega
          rw [crop,ite_eq_left hi',crop,ite_eq_right hi,sub_zero,ite_eq_left he]
          exact ((hw _ (ht hi')).trans (le_add_of_nonneg_left hv)).trans
            (le_add_of_nonneg_right (by split <;> norm_num))
        · rw [crop,ite_eq_right hi',crop,ite_eq_right hi,sub_zero,norm_zero]
          exact add_nonneg (add_nonneg hv (by split <;> norm_num)) (by split <;> norm_num)
    have he (a : ℕ) : (∑ i ∈ Ico 0 t, if i+1 = a then (1:ℝ) else 0) ≤ 1 := by
      refine (sum_le_sum (g := fun i => if i = a-1 then (1:ℝ) else 0)
        (fun i _ => ?_)).trans ?_
      · split_ifs <;> norm_num
        all_goals omega
      · rw [sum_ite_eq']
        split <;> simp
    have hb := sum_le_sum (s := Ico 0 t) (fun i _ => h i)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter] at hb
    have hd : jumps w ((Ico 0 t).filter fun i => i ∈ D) ≤ variation w X :=
      jumps_mono _ (fun i hi => (mem_filter.mp hi).2)
    rw [root_power (by positivity),show (↑(60:ℕ):ℝ)/180 = 1/3 by norm_num]
    unfold jumps at hd ⊢
    linarith [he l, he u, show 0 ≤ variation w X from jumps_nonneg _ _]

theorem cropped_sum {s : Phase} {X : ℝ} (w : ℕ → ℂ)
    {l u : ℕ} (hl : ⌈X⌉₊ ≤ l) (hu : u ≤ ⌈2*X⌉₊) :
    realPrimeWave s X (crop w l u) =
      ∑ i ∈ Ico l u, (Λ i:ℂ) * (w i * wave (s.value i 1)) := by
  unfold realPrimeWave
  rw [← sum_subset (Ico_subset_Ico hl hu) (f := fun i => (Λ i:ℂ)*s.kernel (crop w l u) i)
    (fun i _ hi => by simp [Phase.kernel,crop,hi])]
  exact sum_congr rfl fun i hi => by simp [Phase.kernel,crop,hi]

theorem proposition_4_1 {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ m ξ v : ℝ, 1 ≤ m → m ≤ C*log (2*X) → 0 ≤ v → v ≤ 1 →
      X^(1/2-δ) ≤ |ξ|/m*X^(-(1/m)) → |ξ|/m*X^(-(1/m)) ≤ X^(1+δ) →
      ∀ (L : ℝ), 1 ≤ L → ∀ w : ℕ → ℂ, (∀ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, ‖w i‖ ≤ 1) →
      1 + variation w X ≤ L*X^(1/3:ℝ) →
      ∀ l u : ℕ, ⌈X⌉₊ ≤ l → u ≤ ⌈2*X⌉₊ →
        ‖∑ i ∈ Ico l u, (Λ i:ℂ) * (w i * wave (ξ*((i:ℝ)+v)^(-(1/m))))‖ ≤
          L*X^(1-δ+ε) := by
  have hδ : 0 < ε/2 := by positivity
  filter_upwards [real_mangoldt hδ C,eventually_ge_atTop 1,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 3)]
    with X h hx h3 m ξ v hm hm' hv hv' hf hf' L hL w hw hj l u hl hu
  have hX := one_pos.trans_le hx
  let s : Phase := ⟨1/m,|ξ|,v⟩
  have he : |ξ|/m*X^(-(1/m)) = s.size X := by unfold s Phase.size;ring
  have hξ : 0 < |ξ| := lt_of_le_of_ne (abs_nonneg _) fun hz => by
    rw [← hz,zero_div,zero_mul] at hf
    exact (by positivity : 0 < X^(1/2-δ)).not_ge hf
  have hm₀ : 0 < m := by linarith
  have hpow : 3*L*X^(1-δ+ε/2) ≤ L*X^(1-δ+ε) := by
    rw [show 1-δ+ε = ε/2 + (1-δ+ε/2) by ring,rpow_add hX (ε/2) (1-δ+ε/2),← mul_assoc,mul_comm 3]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (zero_le_one.trans hL)) (by positivity)
  have hs := h s (one_div_pos.mpr hm₀) ((div_le_one hm₀).mpr (by linarith))
    hξ hv hv' (by simpa [s] using hm')
    (hf.trans_eq he) (he.symm.le.trans hf')
  rcases le_total 0 ξ with hpos | hneg
  · have hh := hs _ _ (crop_window hx hL hw hj hl hu)
    rw [cropped_sum w hl hu] at hh
    simpa only [s,Phase.value,mul_one,abs_of_nonneg hpos] using hh.trans hpow
  · have hw' : RealWindow (fun i => conj (crop w l u i)) X (X^(1/180:ℝ)) (3*L) := by
      have hh := crop_window hx hL hw hj hl hu
      refine ⟨fun i => by rw [Complex.norm_conj]; exact hh.norm i,
        fun i hi => hh.support i (fun hz => hi (by simp [hz])),?_,hh.one⟩
      intro i
      simpa only [jumps,← map_sub,Complex.norm_conj] using hh.cost i
    have hh := hs _ _ hw'
    rw [← Complex.norm_conj] at hh
    have heq : conj (realPrimeWave s X (fun i => conj (crop w l u i))) =
        realPrimeWave (⟨1/m,ξ,v⟩ : Phase) X (crop w l u) := by
      simp only [realPrimeWave,map_sum,Phase.kernel,map_mul,Complex.conj_ofReal,
        starRingEnd_self_apply,← wave_neg,s,Phase.value,abs_of_nonpos hneg,neg_mul,neg_neg]
    rw [heq,cropped_sum w hl hu] at hh
    simpa only [Phase.value,mul_one] using hh.trans hpow

/-- Piecewise constant weights are a special case. -/
theorem few_changes {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ m ξ v : ℝ, 1 ≤ m → m ≤ C*log (2*X) → 0 ≤ v → v ≤ 1 →
      X^(1/2-δ) ≤ |ξ|/m*X^(-(1/m)) → |ξ|/m*X^(-(1/m)) ≤ X^(1+δ) →
      ∀ w : ℕ → ℂ, (∀ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, ‖w i‖ ≤ 1) →
      ((changes w X).card:ℝ) ≤ C*X^(1/3:ℝ) →
      ∀ l u : ℕ, ⌈X⌉₊ ≤ l → u ≤ ⌈2*X⌉₊ →
        ‖∑ i ∈ Ico l u, (Λ i:ℂ) * (w i * wave (ξ*((i:ℝ)+v)^(-(1/m))))‖ ≤
          (1+2*C)*X^(1-δ+ε) := by
  classical
  filter_upwards [proposition_4_1 hε C,eventually_ge_atTop 1]
    with X h hx m ξ v hm hm' hv hv' hf hf' w hw hj l u hl hu
  apply h m ξ v hm hm' hv hv' hf hf' (1+2*C) (by linarith) w hw _ l u hl hu
  have ht : variation w X ≤ (changes w X).card * (2:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold variation jumps
    refine (sum_subset (show changes w X ⊆ _ from filter_subset _ _) ?_).symm.le.trans ?_
    · intro i hi hh
      have he : w (i+1) = w i := by
        by_contra h; exact hh (mem_filter.mpr ⟨hi,h⟩)
      simp [he]
    · refine sum_le_sum fun i hi => (norm_sub_le _ _).trans ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hi).1
      linarith [hw i (mem_Ico.mpr ⟨h₁,by omega⟩),
        hw (i+1) (mem_Ico.mpr ⟨by omega,by omega⟩)]
  linarith [one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/3)]

end MillsMeasure
