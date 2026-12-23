module

public import MillsMeasure.Curvature

/-! From real derivatives to sums over the half-open integer interval. -/
@[expose] public noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace MillsMeasure

theorem real_increment {a b : ℝ} (h : a ≤ b) {f f' : ℝ → ℝ}
    (hd : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.Icc a b, f b - f a = f' c * (b-a) := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨_,Set.left_mem_Icc.mpr le_rfl,by simp⟩
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f f' h
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  exact ⟨_,Set.Ioo_subset_Icc_self hc,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

variable {l u : ℕ} {f f' f'' : ℝ → ℝ} {κ D : ℝ}

theorem diff_eq_deriv (hd : ∀ x ∈ Set.Icc (l:ℝ) u, HasDerivAt f (f' x) x)
    {i : ℕ} (hi : i ∈ Ico l u) :
    ∃ c ∈ Set.Icc (l:ℝ) u, diff (fun n => f n) i = f' c := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have ht : Set.Icc (i:ℝ) ((i:ℝ)+1) ⊆ Set.Icc (l:ℝ) u :=
    Set.Icc_subset_Icc (Nat.cast_le.mpr hl) (by exact_mod_cast hu)
  obtain ⟨c,hc,he⟩ := real_increment (le_add_of_nonneg_right (zero_le_one' ℝ))
    (fun x hx => hd x (ht hx))
  exact ⟨c,ht hc,by simpa [diff] using he⟩

theorem rising_of_deriv
    (hd : ∀ x ∈ Set.Icc (l:ℝ) u, HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Set.Icc (l:ℝ) u, HasDerivAt f' (f'' x) x)
    (hk : ∀ x ∈ Set.Icc (l:ℝ) u, κ ≤ f'' x) :
    Rising (fun n => f n) l u κ := by
  intro i hi j hj h
  have hl : (l:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
  have hu : (j:ℝ) + 1 ≤ u := by exact_mod_cast (mem_Ico.mp hj).2
  have hij : (i:ℝ) ≤ j := by exact_mod_cast h
  let t : ℝ := (j:ℝ)-i
  have ht : 0 ≤ t := sub_nonneg.mpr hij
  have hsub (x : ℝ) (hx : x ∈ Set.Icc (i:ℝ) ((i:ℝ)+1)) :
      Set.Icc x (x+t) ⊆ Set.Icc (l:ℝ) u :=
    Set.Icc_subset_Icc (hl.trans hx.1) (by unfold t; linarith [hx.2])
  have hs (x : ℝ) (hx : x ∈ Set.Icc (i:ℝ) ((i:ℝ)+1)) :
      HasDerivAt (fun y => f (y+t) - f y) (f' (x+t) - f' x) x := by
    have h₀ := le_add_of_nonneg_right (a := x) ht
    have he := (hd _ (hsub x hx (Set.right_mem_Icc.mpr h₀))).comp x
      ((hasDerivAt_id' x).add_const t)
    rw [mul_one] at he
    exact he.sub (hd _ (hsub x hx (Set.left_mem_Icc.mpr h₀)))
  obtain ⟨x,hx,he⟩ := real_increment (le_add_of_nonneg_right zero_le_one) hs
  obtain ⟨y,hy,he'⟩ := real_increment (le_add_of_nonneg_right ht)
    (fun y hy => hd' y (hsub x hx hy))
  have hm := mul_le_mul_of_nonneg_right (hk _ (hsub x hx hy)) ht
  rw [add_sub_cancel_left,mul_one,he',add_sub_cancel_left,
    show (i:ℝ) + 1 + t = j+1 by unfold t; ring,
    show (i:ℝ) + t = j by unfold t; ring] at he
  simp only [diff,Nat.cast_add,Nat.cast_one]
  change κ * t ≤ _
  linarith

theorem wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  simp [wave, ← Complex.exp_conj, map_ofNat]

/-- The second derivative bound in terms of the actual derivative bounds.
The curvature need not have an upper bound. -/
theorem second_derivative_test (hd : ∀ x ∈ Set.Icc (l:ℝ) u, HasDerivAt f (f' x) x)
    (hd' : ∀ x ∈ Set.Icc (l:ℝ) u, HasDerivAt f' (f'' x) x)
    (hk : ∀ x ∈ Set.Icc (l:ℝ) u, κ ≤ f'' x)
    (hD : 0 ≤ D) (hb : ∀ x ∈ Set.Icc (l:ℝ) u, |f' x| ≤ D)
    (hp : 0 < κ) (hsmall : κ ≤ 1) :
    ‖∑ i ∈ Ico l u, wave (f i)‖ ≤ 16 * (D+1) / √κ := by
  have h : 0 < √κ := by positivity
  have ht : √κ ≤ 1 := sqrt_le_one.mpr hsmall
  have hb' (i) (hi : i ∈ Ico l u) : |diff (fun n => f n) i| ≤ D := by
    obtain ⟨c,hc,he⟩ := diff_eq_deriv hd hi
    rw [he]
    exact hb c hc
  refine (curvature_sum (rising_of_deriv hd hd' hk) hp h hD hb').trans ?_
  have he : √κ / κ = 1 / √κ := by
    rw [div_eq_div_iff hp.ne' h.ne', ← sq, sq_sqrt hp.le,one_mul]
  rw [he,show 16 * (D+1) / √κ = (2*D+2) * (4/√κ + 2*(1/√κ+1/√κ)) by ring]
  have hl := (le_div_iff₀ h).mpr (show 1 * √κ ≤ 1 by simpa)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end MillsMeasure
