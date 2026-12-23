module

public import MillsMeasure.Abel
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Cast.Order.Ring

/-! Discrete derivative tests. We partition the first differences by their
integer parts, count the two end regions and sum the central band. -/
@[expose] public noncomputable section
open Real Finset
namespace MillsMeasure

def diff (g : ℕ → ℝ) (i : ℕ) := g (i+1) - g i

def Rising (g : ℕ → ℝ) (l u : ℕ) (κ : ℝ) : Prop :=
  ∀ i ∈ Ico l u, ∀ j ∈ Ico l u, i ≤ j → κ * ((j:ℝ)-i) ≤ diff g j - diff g i

variable {g : ℕ → ℝ} {l u : ℕ} {κ η D : ℝ}

theorem Rising.mono (hg : Rising g l u κ) (hκ : 0 ≤ κ)
    {i j : ℕ} (hi : i ∈ Ico l u) (hj : j ∈ Ico l u) (h : i ≤ j) : diff g i ≤ diff g j :=
  sub_nonneg.mp (le_trans (mul_nonneg hκ (sub_nonneg.mpr (Nat.cast_le.mpr h))) (hg _ hi _ hj h))

theorem exceptional_count (hg : Rising g l u κ) (hκ : 0 < κ) (hη : 0 < η)
    {S : Finset ℕ} (hs : S ⊆ Ico l u) (hd : ∀ i ∈ S, ∀ j ∈ S, diff g j - diff g i ≤ η) :
    (S.card : ℝ) ≤ η / κ + 1 := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp only [h,card_empty,Nat.cast_zero]; positivity
  have hm := S.min'_mem h
  have hM := S.max'_mem h
  have hle := S.min'_le _ hM
  have ht := (hg _ (hs hm) _ (hs hM) hle).trans (hd _ hm _ hM)
  have hsub : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun i hi => mem_Icc.mpr ⟨S.min'_le _ hi,S.le_max' _ hi⟩
  have hk : (S.card:ℝ) ≤ (Icc (S.min' h) (S.max' h)).card := by
    exact_mod_cast card_le_card hsub
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add_one] at hk
  rw [← sub_le_iff_le_add, le_div_iff₀ hκ]
  nlinarith

theorem sum_wave_trivial (g : ℕ → ℝ) (S : Finset ℕ) :
    ‖∑ i ∈ S, wave (g i)‖ ≤ (S.card:ℝ) := by
  simpa only [norm_wave, sum_const,nsmul_eq_mul,mul_one] using
    (norm_sum_le S (fun i => wave (g i)))

variable {w : ℕ → ℂ}

theorem weighted_band (hw : ∀ i, ‖w i‖ ≤ 1) (hg : Rising g l u κ)
    (hκ : 0 ≤ κ) (hη : 0 < η) (k : ℤ)
    (hb : ∀ i ∈ Ico l u, η ≤ diff g i - k ∧ diff g i - k ≤ 1-η) :
    ‖∑ i ∈ Ico l u, w i * wave (g i)‖ ≤ (1 + jumps w (Ico l u)) * (4/η) := by
  have hs (n) (_ : l ≤ n) (hn : n ≤ u) : ‖∑ i ∈ Ico l n, wave (g i)‖ ≤ 4/η := by
    have ht : Ico l n ⊆ Ico l u := Ico_subset_Ico_right hn
    exact increasing_band _ _ _ k hη (fun i hi => hb _ (ht hi))
      (fun i hi j hj hij => hg.mono hκ (ht hi) (ht hj) hij)
  exact (abel_bound w (by positivity) hs).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (hw _) _) (by positivity))

theorem central_band (hw : ∀ i, ‖w i‖ ≤ 1) (hg : Rising g l u κ) (hκ : 0 ≤ κ) (hη : 0 < η) (k : ℤ) :
    ‖∑ i ∈ Ico l u with η ≤ diff g i - k ∧ diff g i - k ≤ 1-η, w i * wave (g i)‖ ≤
      (1 + jumps w ((Ico l u).filter fun i => ⌊diff g i⌋ = k)) * (4/η) := by
  let S := (Ico l u).filter fun i => η ≤ diff g i - k ∧ diff g i - k ≤ 1-η
  change ‖∑ i ∈ S, w i * wave (g i)‖ ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty,norm_zero]
    exact mul_nonneg (add_nonneg zero_le_one (jumps_nonneg _ _)) (by positivity)
  have hm := mem_filter.mp (S.min'_mem h)
  have hM := mem_filter.mp (S.max'_mem h)
  have he : S = Ico (S.min' h) (S.max' h + 1) := by
    ext i
    constructor
    · exact fun hi => mem_Ico.mpr ⟨S.min'_le _ hi,Nat.lt_succ_of_le (S.le_max' _ hi)⟩
    · intro hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      have hi' := mem_Ico.mpr ⟨(mem_Ico.mp hm.1).1.trans hl,
        lt_of_le_of_lt (Nat.le_of_lt_succ hu) (mem_Ico.mp hM.1).2⟩
      exact mem_filter.mpr ⟨hi',hm.2.1.trans (sub_le_sub (hg.mono hκ hm.1 hi' hl) le_rfl),
        (sub_le_sub (hg.mono hκ hi' hM.1 (Nat.le_of_lt_succ hu)) le_rfl).trans hM.2.2⟩
  have hs : S ⊆ (Ico l u).filter fun i => ⌊diff g i⌋ = k := by
    intro i hi
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,Int.floor_eq_iff.mpr (by constructor <;> linarith)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (add_le_add_right (jumps_mono w hs) 1) (by positivity))
  rw [he]
  apply weighted_band hw _ hκ hη k
  · intro i hi
    rw [← he] at hi
    exact (mem_filter.mp hi).2
  · intro i hi j hj hij
    rw [← he] at hi hj
    exact hg _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 hij

theorem floor_band (hw : ∀ i, ‖w i‖ ≤ 1) (hg : Rising g l u κ) (hκ : 0 < κ) (hη : 0 < η) (k : ℤ) :
    ‖∑ i ∈ Ico l u with ⌊diff g i⌋ = k, w i * wave (g i)‖ ≤
      (1 + jumps w ((Ico l u).filter fun i => ⌊diff g i⌋ = k)) * (4/η) + 2*(η/κ+1) := by
  let B := (Ico l u).filter fun i => ⌊diff g i⌋ = k
  let C (i) := η ≤ diff g i - k ∧ diff g i - k ≤ 1-η
  have he : B.filter C = (Ico l u).filter C := by
    ext i
    simp only [B, C,mem_filter,Int.floor_eq_iff]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hi,ha,hb⟩
      exact ⟨⟨hi,by constructor <;> linarith⟩,ha,hb⟩
  let A := B.filter fun i => diff g i - k < η
  let Z := B.filter fun i => 1-η < diff g i - k
  have ha : (A.card:ℝ) ≤ η/κ+1 := by
    refine exceptional_count hg hκ hη ((filter_subset _ _).trans (filter_subset _ _)) ?_
    intro i hi j hj
    have hi' := (Int.floor_eq_iff.mp (mem_filter.mp (mem_filter.mp hi).1).2).1
    linarith [(mem_filter.mp hj).2]
  have hz : (Z.card:ℝ) ≤ η/κ+1 := by
    refine exceptional_count hg hκ hη ((filter_subset _ _).trans (filter_subset _ _)) ?_
    intro i hi j hj
    have hj' := (Int.floor_eq_iff.mp (mem_filter.mp (mem_filter.mp hj).1).2).2
    linarith [(mem_filter.mp hi).2]
  have hs : (B.filter fun i => ¬C i) ⊆ A ∪ Z := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    unfold C at hc
    simp only [A,Z,mem_union,mem_filter,hi,true_and]
    exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' => hc ⟨le_of_not_gt h,h'⟩
  change ‖∑ i ∈ B, w i * wave (g i)‖ ≤ _
  rw [← sum_filter_add_sum_filter_not B C,he]
  refine (norm_add_le _ _).trans (add_le_add (central_band hw hg hκ.le hη k)
    ((weighted_trivial hw _ _).trans ?_))
  have hh := (card_le_card hs).trans (card_union_le A Z)
  exact (show ((B.filter fun i => ¬C i).card:ℝ) ≤ A.card + (Z.card:ℝ) by exact_mod_cast hh).trans
    (by linarith)

theorem weighted_curvature_sum (hw : ∀ i, ‖w i‖ ≤ 1) (hg : Rising g l u κ) (hκ : 0 < κ) (hη : 0 < η)
    (hD : 0 ≤ D) (hd : ∀ i ∈ Ico l u, |diff g i| ≤ D) :
    ‖∑ i ∈ Ico l u, w i * wave (g i)‖ ≤
      jumps w (Ico l u) * (4/η) + (2*D+2) * (4/η + 2*(η/κ+1)) := by
  let K := Icc ⌊-D⌋ ⌊D⌋
  have hm (i) (hi : i ∈ Ico l u) : ⌊diff g i⌋ ∈ K :=
    mem_Icc.mpr ⟨Int.floor_mono (abs_le.mp (hd i hi)).1,Int.floor_mono (abs_le.mp (hd i hi)).2⟩
  have hc : (K.card:ℝ) ≤ 2*D + 2 := by
    have ht := Int.floor_mono (show -D ≤ D by linarith)
    unfold K
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    linarith [Int.floor_le D,Int.lt_floor_add_one (-D)]
  rw [← sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le_of_le K (fun k _ => floor_band hw hg hκ hη k)).trans ?_
  simp only [sum_add_distrib, ← sum_mul,jumps,sum_fiberwise_of_maps_to hm,
    sum_const,nsmul_eq_mul,mul_one]
  have ht := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 4/η + 2*(η/κ+1) by positivity)
  linarith

theorem curvature_sum (hg : Rising g l u κ) (hκ : 0 < κ) (hη : 0 < η)
    (hD : 0 ≤ D) (hd : ∀ i ∈ Ico l u, |diff g i| ≤ D) :
    ‖∑ i ∈ Ico l u, wave (g i)‖ ≤ (2*D+2) * (4/η + 2*(η/κ+1)) := by
  simpa [jumps] using weighted_curvature_sum (w := fun _ => 1)
    (fun _ => le_of_eq norm_one) hg hκ hη hD hd

end MillsMeasure
