module

public import MillsMeasure.Initial
public import MillsMeasure.Dimension
public import MillsMeasure.FourierAverage

/-! Theorem 1.2 and Corollary 1.3. The arithmetic input is the same
one as in the exact gauge theorem. -/
@[expose] public noncomputable section
open Real Set MeasureTheory Filter BoundedContinuousFunction
namespace MillsMeasure

theorem fill_head {ι : Type*} {f : ℕ → ι → ℝ} {b : ℕ → ℝ} {e D : ℝ}
    (hh : ∀ l i, f l i ≤ b l)
    (ht : ∀ᶠ l : ℕ in atTop, ∀ i, f l i ≤ D * ((2:ℝ)^l)^(-e)) :
    ∃ C : ℝ, 0 < C ∧ ∀ l i, f l i ≤ C * ((2:ℝ)^(-e))^l := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let a (l : ℕ) := |b l| / ((2:ℝ)^(-e))^l
  let B := ∑ i ∈ Finset.range N, a i
  have h₀ (l : ℕ) : 0 ≤ a l := by unfold a; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => h₀ i
  refine ⟨1+|D|+B,by positivity,fun l i => ?_⟩
  rcases le_or_gt N l with h | h
  · refine (hN l h i).trans ?_
    rw [← rpow_natCast_mul (by norm_num),mul_comm (l:ℝ),rpow_mul_natCast (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (by positivity)
  · have hs : a l ≤ B := Finset.single_le_sum (fun i _ => h₀ i) (Finset.mem_range.mpr h)
    exact (hh l i).trans ((le_abs_self _).trans ((div_le_iff₀ (by positivity)).mp
      (hs.trans (by linarith [abs_nonneg D]))))

theorem reverse_weight {x t C q α : ℝ} (h : x*(1+|t|)^α ≤ C*q) :
    x ≤ C*(1+|t|)^(-α)*q := by
  rw [rpow_neg (by positivity),mul_right_comm,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

theorem change_relation (S : Set ℝ) (k n l : ℕ) (ξ : ℝ) :
    dyadicDifference S k n l ξ = changeBlock S (n+k) (n+l) (-ξ) := by
  simp only [dyadicDifference,changeBlock,blockIntegral,neg_mul,mul_neg]

theorem decay_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) : Decay (hausdorff.restrict S) α := by
  obtain ⟨k,hk⟩ := h.starts
  let q := (2:ℝ)^(-slack α)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos
    (slack_bounds ha ha').1)
  have hk₀ : Compatible k k id := Or.inl ⟨rfl,rfl⟩
  obtain ⟨C,hC,hinit⟩ := fill_head
    (f := fun l ξ => ‖blockIntegral S k k l ξ‖ * (1+|ξ|)^α)
    (uniform_block hs h.subset ha ha' hk₀) (initial_tail hs ha ha' hk)
  obtain ⟨D,hD,hstep⟩ := fill_head
    (f := fun l (i : ℕ × ℝ) => ‖changeBlock S (i.1+k) l i.2‖ * (1+|i.2|)^α)
    (fun l i => uniform_change hs h.subset ha ha' _ l i.2)
    ((change_tail hs ha ha').mono fun _ ht i => ht S k hk _ (Nat.le_add_left _ _) i.2)
  let E := C*(1-q)⁻¹+D
  have hr := sub_pos.mpr hq'
  have hE : 0 < E := by unfold E; positivity
  refine decay_of_stage_estimates hs h k hE hq.le hq' ?_ ?_
  · intro ξ
    have ht := dyadic_stage_sum hs h.subset (Nat.zero_le k) le_rfl ξ
    have hb (l : ℕ) :
        ‖∫ x in dyadicBand k (0+l), innerProbChar (-(2*π)*ξ) x ∂stage S k‖ ≤
          C*(1+|ξ|)^(-α)*q^l := by
      have hh := hinit l (-ξ)
      rw [abs_neg] at hh
      simpa only [blockIntegral,Nat.zero_add,mul_neg,neg_mul] using reverse_weight hh
    have hg := (hasSum_geometric_of_lt_one hq.le hq').mul_left (C*(1+|ξ|)^(-α))
    refine (ht.norm_le_of_bounded hg hb).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity)
  · intro n l ξ
    have hh : ‖changeBlock S (n+k) (n+l) (-ξ)‖ * (1+|-ξ|)^α ≤ D*q^(n+l) :=
      hstep (n+l) (n,-ξ)
    rw [abs_neg,← change_relation] at hh
    exact (reverse_weight hh).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))
        (by positivity))

theorem dimension_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S) :
    2/37 ≤ fourierDimension S :=
  dimension_of_section_decay hs h fun j p hp _ _ ha ha' =>
    decay_of_input hs (Or.inr ⟨j,p,hp,rfl⟩) ha ha'

/-- The sharp short-interval estimate gives arbitrarily slow growth of the
dyadic mean squares on every nonempty section. -/
theorem section_average (hs : SchoenfeldInput) {j p : ℕ} (hp : p ∈ labels K j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      ∫ ξ in Icc (-(2:ℝ)^n) (2^n), ‖transform (node j p) ξ‖^2 ≤ D*(2^ε)^n := by
  obtain ⟨N,h⟩ := regular_exists hs
  have hp' : 2 ≤ p := (label_prime (Subset.refl K) ⟨p,hp⟩).two_le
  let f (k : ℕ) (a : ℝ) := (2:ℝ)^k * (node j p).real (Icc a (a + ((2:ℝ)^k)⁻¹))
  have hh (k : ℕ) (a : ℝ) : f k a ≤ (2:ℝ)^k * (node j p).real univ :=
    mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (by positivity)
  have ht : ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, f k a ≤ 4 * ((2:ℝ)^k)^ε := by
    have hu := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    filter_upwards [hu.eventually (eventually_R he),
      (tendsto_inv_atTop_nhdsGT_zero.comp hu).eventually
        (h.all_intervals hs (by norm_num : (1:ℝ) < 2) hp' j)] with k hR hb a
    have hd : 0 < (2:ℝ)^k := by positivity
    have hm := hb a (a + ((2:ℝ)^k)⁻¹) (le_add_of_nonneg_right (by positivity))
      (by simp)
    rw [add_sub_cancel_left, gauge, inv_inv] at hm
    refine (mul_le_mul_of_nonneg_left hm hd.le).trans ?_
    rw [mul_left_comm ((2:ℝ)^k), ← mul_assoc ((2:ℝ)^k), mul_inv_cancel₀ hd.ne', one_mul]
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hR (by norm_num)
  obtain ⟨C,hC,hb⟩ := fill_head (e := -ε) (D := 4) hh (by simpa only [neg_neg] using ht)
  rw [neg_neg] at hb
  apply fourier_average (one_lt_rpow (by norm_num) he) hC
  intro k a b hab
  rw [show b = a + ((2:ℝ)^k)⁻¹ by linarith]
  exact hb k a

theorem section_cube (hs : SchoenfeldInput) {j p : ℕ} (hp : p ∈ labels K j) :
    Integrable (fun ξ => transform (node j p) ξ ^ 3) := by
  have hd := decay_of_input hs (Or.inr ⟨j,p,hp,rfl⟩) (α := 1/40) (by norm_num) (by norm_num)
  rw [← node_exact_of_input hs hp] at hd
  obtain ⟨D,_,hb⟩ := section_average hs hp (ε := 1/80) (by norm_num)
  exact hd.integrable_cube (by norm_num) (by norm_num) hb

/-- Use inversion on a compact section for three summands. Each further
summand translates the interval by a fixed point of that section. -/
theorem intervals_of_input (hs : SchoenfeldInput) {S : Set ℝ} (h : Admissible S)
    {n : ℕ} (hn : 3 ≤ n) : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ sums S n := by
  obtain ⟨j,p,hp,hsub⟩ := compact_part h
  induction n, hn using Nat.le_induction with
  | base =>
    have hc : IsCompact (prefixSet j p) := compact_cylinder j hp.1
    have hm : 0 < node j p univ := by
      rw [node_exact_of_input hs hp, Measure.restrict_apply_univ]
      exact (exact_prefix_of_input hs hp).1.1
    have ha : ∀ᵐ x ∂node j p, x ∈ prefixSet j p := by
      rw [node_exact_of_input hs hp]
      exact ae_restrict_mem hc.measurableSet
    obtain ⟨ν,hν,hpos,hcar,ht⟩ := exists_convolution hc ha hm 3
    have hi : Integrable (transform ν) := by
      rw [funext ht]
      exact section_cube hs hp
    obtain ⟨a,b,hab,hi'⟩ :=
      interval_of_integrable_transform (compact_sums hc 3).isClosed hcar hpos hi
    exact ⟨a,b,hab,hi'.trans (sums_subset hsub 3)⟩
  | succ n _ ih =>
    obtain ⟨x,hx⟩ := hp.2
    obtain ⟨a,b,hab,hi⟩ := ih
    refine ⟨a+x,b+x,add_lt_add_left hab x,fun y hy => ?_⟩
    rw [sums]
    exact Set.mem_add.mpr ⟨y-x,hi ⟨by linarith [hy.1],by linarith [hy.2]⟩,x,hsub hx,
      sub_add_cancel y x⟩

end MillsMeasure
