module

public import Sidon.NumberTheory.DirichletMeanSquare

/-! Mean-square bound for finite exponential sums under a local mass bound.
Coincident frequencies are allowed, with their weights added. -/

@[expose] public noncomputable section
open Real Sidon Finset
open scoped ComplexConjugate Classical
namespace MillsMeasure.Prune

variable {ι : Type*} {S : Finset ι} {w ω : ι → ℝ} {T U B : ℝ}

/-- Separate the two signs in each unit bin for the distance from `x`. -/
private theorem bin_mass (hT : 2 ≤ T) {x : ℝ} (hx : |x| ≤ T)
    (hloc : ∀ y : ℝ, |y| ≤ 4*T → ∀ s : Finset ι, s ⊆ S →
      (∀ i ∈ s, |ω i - y| ≤ 1) → (∑ i ∈ s, w i) ≤ B)
    (k : ℕ) (hk : (k:ℝ) ≤ 2*T) :
    (∑ i ∈ S with ⌊|x - ω i|⌋₊ = k, w i) ≤ 2*B := by
  let s := S.filter fun i => ⌊|x - ω i|⌋₊ = k
  have hs : s ⊆ S := filter_subset _ _
  have hm (i : ι) (hi : i ∈ s) : (k:ℝ) ≤ |x - ω i| ∧ |x - ω i| < k + 1 := by
    rw [← (mem_filter.mp hi).2]
    exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
  change (∑ i ∈ s, w i) ≤ 2*B
  rw [← sum_filter_add_sum_filter_not s (fun i => ω i ≤ x), two_mul]
  have hkn := Nat.cast_nonneg (α := ℝ) k
  apply add_le_add
  · refine hloc (x-k) ?_ _ ((filter_subset _ _).trans hs) ?_
    · rw [abs_le] at hx ⊢
      constructor <;> linarith
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have h := hm i hi
      rw [abs_of_nonneg (sub_nonneg.mpr hi')] at h
      rw [abs_le]
      constructor <;> linarith
  · refine hloc (x+k) ?_ _ ((filter_subset _ _).trans hs) ?_
    · rw [abs_le] at hx ⊢
      constructor <;> linarith
    · intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      have h := hm i hi
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hi'))] at h
      rw [abs_le]
      constructor <;> linarith

theorem bins_le (hT : 2 ≤ T) (hω : ∀ i ∈ S, |ω i| ≤ T)
    (hloc : ∀ y : ℝ, |y| ≤ 4*T → ∀ s : Finset ι, s ⊆ S →
      (∀ i ∈ s, |ω i - y| ≤ 1) → (∑ i ∈ s, w i) ≤ B)
    {x : ℝ} (hx : |x| ≤ T) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (g : ι → ℝ) (hg : ∀ i ∈ S, g i ≤ w i * f ⌊|x - ω i|⌋₊) :
    (∑ i ∈ S, g i) ≤ 2*B * ∑ k ∈ range (⌊2*T⌋₊+1), f k := by
  have him : ∀ i ∈ S, ⌊|x - ω i|⌋₊ ∈ range (⌊2*T⌋₊+1) := by
    intro i hi
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono ((abs_sub x (ω i)).trans (by linarith [hω i hi]))
  rw [← sum_fiberwise_of_maps_to him g, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' : (k:ℝ) ≤ 2*T :=
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hk))).trans
      (Nat.floor_le (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bin_mass hT hx hloc k hk') (hf k))
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  simpa only [he] using hg i hi

private theorem character_bin_le (hU : 1 ≤ U) (d : ℝ) :
    ‖∫ t in (0:ℝ)..U, frequencyChar d t‖ ≤ 4*U / ((⌊|d|⌋₊:ℝ) + 1) := by
  have hu : 0 ≤ U := by linarith
  by_cases hd : |d| < 1
  · have hh := intervalIntegral.norm_integral_le_integral_norm
      (f := frequencyChar d) (μ := MeasureTheory.volume) hu
    simp only [norm_frequencyChar, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hh
    rw [Nat.floor_eq_zero.mpr hd]
    norm_num
    linarith
  · have hp : 0 < |d| := by linarith
    refine (norm_integral_frequencyChar_le (abs_pos.mp hp) U).trans ?_
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith [Nat.floor_le (abs_nonneg d)]

private theorem frequency_add (d x y : ℝ) :
    frequencyChar d (x+y) = frequencyChar d x * frequencyChar d y := by
  simp only [frequencyChar, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

private theorem shift_square (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (x : ℝ) :
    (∫ t in x..x+4, ‖finiteFrequencySum S a ω t‖^2) =
      (∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) * frequencyChar (ω i-ω j) x *
        ∫ t in (0:ℝ)..4, frequencyChar (ω i-ω j) t).re := by
  let a' (i : ι) := a i * frequencyChar (ω i) x
  have hshift (t : ℝ) : finiteFrequencySum S a ω (x+t) = finiteFrequencySum S a' ω t := by
    simp only [finiteFrequencySum, frequency_add, a', mul_assoc]
  have h := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := (4:ℝ))
    (fun t => ‖finiteFrequencySum S a ω t‖^2) x
  simp only [add_zero, hshift, integral_finiteFrequencySum_norm_sq] at h
  rw [← h]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← frequencyChar_mul_conj]
  unfold a'
  rw [map_mul]
  ring

private theorem integrate_rows (S : Finset ι) (b : ι → ι → ℂ) (ω : ι → ℝ) :
    (∫ u in (0:ℝ)..1, (∑ i ∈ S, ∑ j ∈ S, b i j * frequencyChar (ω i-ω j) u).re) =
      (∑ i ∈ S, ∑ j ∈ S, b i j * ∫ u in (0:ℝ)..1, frequencyChar (ω i-ω j) u).re := by
  let G (u : ℝ) := ∑ i ∈ S, ∑ j ∈ S, b i j * frequencyChar (ω i-ω j) u
  have hG : Continuous G := by unfold G; fun_prop
  have h := Complex.reCLM.intervalIntegral_comp_comm
    (μ := MeasureTheory.volume) (hG.intervalIntegrable 0 1)
  change (∫ u in (0:ℝ)..1, (G u).re) = (∫ u in (0:ℝ)..1, G u).re at h
  unfold G at h
  rw [h, intervalIntegral.integral_finsetSum (fun i _ =>
    (by fun_prop : Continuous (fun u : ℝ =>
        ∑ j ∈ S, b i j * frequencyChar (ω i-ω j) u)).intervalIntegrable 0 1)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous (fun u : ℝ =>
        b i j * frequencyChar (ω i-ω j) u)).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul]

/-- Average the translated four-unit windows over a unit interval, so that the
frequency response is a product of two factors with reciprocal decay. -/
private theorem average_windows (S : Finset ι) (a : ι → ℂ) (ω : ι → ℝ) (L : ℝ) :
    (∫ t in L..(L+3), ‖finiteFrequencySum S a ω t‖^2) ≤
      (∑ i ∈ S, ∑ j ∈ S, a i * conj (a j) * frequencyChar (ω i-ω j) (L-1) *
        (∫ v in (0:ℝ)..4, frequencyChar (ω i-ω j) v) *
        ∫ u in (0:ℝ)..1, frequencyChar (ω i-ω j) u).re := by
  let b (i j : ι) := a i * conj (a j) * frequencyChar (ω i-ω j) (L-1) *
    ∫ v in (0:ℝ)..4, frequencyChar (ω i-ω j) v
  let I := ∫ t in L..(L+3), ‖finiteFrequencySum S a ω t‖^2
  let G (u : ℝ) := (∑ i ∈ S, ∑ j ∈ S, b i j * frequencyChar (ω i-ω j) u).re
  have hG : Continuous G := by unfold G; fun_prop
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : I ≤ G u := by
    have hf := (continuous_finiteFrequencySum S a ω).norm.pow 2
    calc
      I ≤ ∫ t in (L-1+u)..(L-1+u+4), ‖finiteFrequencySum S a ω t‖^2 := by
        exact intervalIntegral.integral_mono_interval (by linarith [hu.2]) (by linarith)
          (by linarith [hu.1]) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (hf.intervalIntegrable _ _)
      _ = G u := by
        rw [shift_square]
        unfold G b
        congr 1
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [frequency_add]
        ring
  calc
    I = ∫ _u in (0:ℝ)..1, I := by simp
    _ ≤ ∫ u in (0:ℝ)..1, G u := intervalIntegral.integral_mono_on zero_le_one
      intervalIntegrable_const (hG.intervalIntegrable _ _) hbound
    _ = _ := integrate_rows S b ω

private theorem double_character_bound (d : ℝ) :
    ‖∫ v in (0:ℝ)..4, frequencyChar d v‖ * ‖∫ u in (0:ℝ)..1, frequencyChar d u‖ ≤
      64 / (((⌊|d|⌋₊:ℝ)+1)^2) := by
  refine (mul_le_mul (character_bin_le (by norm_num : (1:ℝ) ≤ 4) d)
    (character_bin_le le_rfl d) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm, sq]
  norm_num

private theorem square_bins (N : ℕ) :
    (∑ k ∈ range N, 64 / (((k:ℝ)+1)^2)) ≤ 128 := by
  let A (k : ℕ) := 128/((k:ℝ)+1)
  calc
    _ ≤ ∑ k ∈ range N, (A k - A (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      unfold A
      push_cast
      field_simp
      linarith [Nat.cast_nonneg (α := ℝ) k]
    _ = A 0 - A N := sum_range_sub' A N
    _ ≤ _ := by
      have hN : 0 ≤ A N := by unfold A; positivity
      exact (sub_le_self _ hN).trans (by norm_num [A])

/-- A local frequency mass bound controls the mean square on every interval
of length three. The second factor is the actual total coefficient mass. -/
theorem frequency_sharp (S : Finset ι) (w ω : ι → ℝ) (a : ι → ℂ)
    {T B : ℝ} (hT : 2 ≤ T) (hB : 0 < B)
    (hω : ∀ i ∈ S, |ω i| ≤ T) (ha : ∀ i ∈ S, ‖a i‖ ≤ w i)
    (hloc : ∀ y : ℝ, |y| ≤ 4*T → ∀ s : Finset ι, s ⊆ S →
      (∀ i ∈ s, |ω i - y| ≤ 1) → (∑ i ∈ s, w i) ≤ B) (L : ℝ) :
    (∫ t in L..(L+3), ‖finiteFrequencySum S a ω t‖^2) ≤ 10000 * B * ∑ i ∈ S, ‖a i‖ := by
  let K (d : ℝ) := ‖∫ v in (0:ℝ)..4, frequencyChar d v‖ *
    ‖∫ u in (0:ℝ)..1, frequencyChar d u‖
  have hrow (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, ‖a j‖ * K (ω i-ω j)) ≤ 10000 * B := by
    calc
      _ ≤ 2*B * ∑ k ∈ range (⌊2*T⌋₊+1), 64 / (((k:ℝ)+1)^2) := by
        refine bins_le hT hω hloc (hω i hi) _ (fun _ => by positivity) _ ?_
        intro j hj
        exact mul_le_mul (ha j hj) (double_character_bound _) (by unfold K; positivity)
          ((norm_nonneg _).trans (ha j hj))
      _ ≤ 2*B * 128 := mul_le_mul_of_nonneg_left (square_bins _) (by positivity)
      _ ≤ _ := by linarith
  refine (average_windows S a ω L).trans ?_
  rw [mul_comm (10000 * B), sum_mul]
  simp only [Complex.re_sum]
  refine sum_le_sum fun i hi => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hrow i hi) (norm_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  refine (Complex.re_le_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj, norm_frequencyChar, one_mul, K, mul_assoc]
  exact le_rfl

end MillsMeasure.Prune
