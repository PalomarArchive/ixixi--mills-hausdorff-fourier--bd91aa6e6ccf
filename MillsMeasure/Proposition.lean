module

public import MillsMeasure.FD2

/-! Proposition 4.1 for either sign and for truncated intervals. We count
changes of the sampled weight, which are bounded by the number of cuts
of any piecewise constant extension to the real interval. -/
@[expose] public noncomputable section
open Real Filter Finset
open scoped ArithmeticFunction ComplexConjugate
namespace MillsMeasure

open Classical in
def changes (w : ℕ → ℂ) (X : ℝ) :=
  (Ico ⌈X⌉₊ (⌈2*X⌉₊-1)).filter fun i => w (i+1) ≠ w i

def crop (w : ℕ → ℂ) (l u i : ℕ) := if i ∈ Ico l u then w i else 0

theorem crop_window {X C : ℝ} (hx : 1 ≤ X) (hc : 0 < C) {w : ℕ → ℂ}
    (hw : ∀ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, ‖w i‖ ≤ 1)
    (hj : ((changes w X).card:ℝ) ≤ C*X^(1/3:ℝ))
    {l u : ℕ} (hl : ⌈X⌉₊ ≤ l) (hu : u ≤ ⌈2*X⌉₊) :
    RealWindow (crop w l u) X (X^(1/180:ℝ)) (5+2*C) := by
  classical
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
    let D := (Ico 0 t).filter fun i => crop w l u (i+1) ≠ crop w l u i
    have hs : D ⊆ insert (l-1) (insert (u-1) (changes w X)) := by
      intro i hi
      have hh := (mem_filter.mp hi).2
      simp only [mem_insert,changes,mem_filter,mem_Ico]
      simp only [crop,mem_Ico] at hh
      split_ifs at hh <;> first | contradiction | omega | exact Or.inr (Or.inr ⟨by omega,hh⟩)
    have hd : (D.card:ℝ) ≤ (changes w X).card + 2 := by
      have h₁ := card_le_card hs
      have h₂ := card_insert_le (l-1) (insert (u-1) (changes w X))
      have h₃ := card_insert_le (u-1) (changes w X)
      exact_mod_cast (show D.card ≤ (changes w X).card + 2 by omega)
    have he : jumps (crop w l u) (Ico 0 t) ≤ (D.card:ℝ)*2 := by
      rw [← nsmul_eq_mul,← sum_const]
      unfold jumps
      refine (sum_subset (filter_subset (s := Ico 0 t)
        (fun i => crop w l u (i+1) ≠ crop w l u i)) ?_).symm.le.trans ?_
      · intro i hi hh
        have hh' : crop w l u (i+1) = crop w l u i := by
          by_contra h; exact hh (mem_filter.mpr ⟨hi,h⟩)
        simp [hh']
      · exact sum_le_sum fun i _ => (norm_sub_le _ _).trans (by linarith [hn i,hn (i+1)])
    rw [root_power (by positivity),show (↑(60:ℕ):ℝ)/180 = 1/3 by norm_num]
    linarith [one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/3)]

theorem cropped_sum {s : Phase} {X : ℝ} (w : ℕ → ℂ)
    {l u : ℕ} (hl : ⌈X⌉₊ ≤ l) (hu : u ≤ ⌈2*X⌉₊) :
    realPrimeWave s X (crop w l u) =
      ∑ i ∈ Ico l u, (Λ i:ℂ) * (w i * wave (s.value i 1)) := by
  unfold realPrimeWave
  rw [← sum_subset (Ico_subset_Ico hl hu) (f := fun i => (Λ i:ℂ)*s.kernel (crop w l u) i)
    (fun i _ hi => by simp [Phase.kernel,crop,hi])]
  exact sum_congr rfl fun i hi => by simp [Phase.kernel,crop,hi]

theorem proposition_4_1 {ε C : ℝ} (hε : 0 < ε) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, ∀ m ξ v : ℝ, 9 ≤ m → m ≤ C*log X → 0 ≤ v → v ≤ 1 →
      X^(1/2-δ) ≤ |ξ|/m*X^(-(1/m)) → |ξ|/m*X^(-(1/m)) ≤ X^(1+δ) →
      ∀ w : ℕ → ℂ, (∀ i ∈ Ico ⌈X⌉₊ ⌈2*X⌉₊, ‖w i‖ ≤ 1) →
      ((changes w X).card:ℝ) ≤ C*X^(1/3:ℝ) →
      ∀ l u : ℕ, ⌈X⌉₊ ≤ l → u ≤ ⌈2*X⌉₊ →
        ‖∑ i ∈ Ico l u, (Λ i:ℂ) * (w i * wave (ξ*((i:ℝ)+v)^(-(1/m))))‖ ≤
          (5+2*C)*X^(1-δ+ε) := by
  filter_upwards [real_mangoldt hε C,eventually_ge_atTop 1]
    with X h hx m ξ v hm hm' hv hv' hf hf' w hw hj l u hl hu
  have hX := one_pos.trans_le hx
  let s : Phase := ⟨1/m,|ξ|,v⟩
  have he : |ξ|/m*X^(-(1/m)) = s.size X := by unfold s Phase.size;ring
  have hξ : 0 < |ξ| := lt_of_le_of_ne (abs_nonneg _) fun hz => by
    rw [← hz,zero_div,zero_mul] at hf
    exact (by positivity : 0 < X^(1/2-δ)).not_ge hf
  have hm₀ : 0 < m := by linarith
  have hs := h s (one_div_pos.mpr hm₀) ((div_le_one hm₀).mpr (by linarith))
    hξ hv hv' (by simpa [s] using hm'.trans (mul_le_mul_of_nonneg_left
      (log_le_log hX (by linarith : X ≤ 2*X)) hc.le))
    (hf.trans_eq he) (he.symm.le.trans hf')
  rcases le_total 0 ξ with hpos | hneg
  · have hh := hs _ _ (crop_window hx hc hw hj hl hu)
    rw [cropped_sum w hl hu] at hh
    simpa only [s,Phase.value,mul_one,abs_of_nonneg hpos] using hh
  · have hw' : RealWindow (fun i => conj (crop w l u i)) X (X^(1/180:ℝ)) (5+2*C) := by
      have hh := crop_window hx hc hw hj hl hu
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
    simpa only [Phase.value,mul_one] using hh

end MillsMeasure
