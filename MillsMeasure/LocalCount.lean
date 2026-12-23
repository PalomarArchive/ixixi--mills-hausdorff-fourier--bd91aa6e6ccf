module

public import MillsMeasure.Gaps
public import MillsRigidity.PrimeDiameter

/-! Additive and sieve estimates for the actual child labels which can
meet a closed interval. -/
@[expose] public noncomputable section
open Filter Real
open scoped Topology
namespace MillsMeasure

def loss (p : ℝ) := 2 + 6 * √((p+1)^3) * (log ((p+1)^3))^2

theorem loss_pos {p : ℝ} : 0 < loss p := by unfold loss; positivity

theorem loss_small :
    ∀ᶠ p : ℕ in atTop, loss p ≤ exp ((7/4) * log p) := by
  have ht : Tendsto (fun x : ℝ => log x ^ 2 / x ^ (1/4:ℝ)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2
      (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/866 by norm_num))),
    log_label_tendsto.eventually (eventually_ge_atTop 1), eventually_ge_atTop 3] with p hp hl h3
  have hp3 : (3:ℝ) ≤ p := by exact_mod_cast h3
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : (p:ℝ)+1 ≤ 2*p := by linarith
  have hsr : √(((p:ℝ)+1)^3) ≤ 4 * p * √p := by
    rw [show ((p:ℝ)+1)^3 = ((p:ℝ)+1)^2 * (p+1) by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
    have h : √((p:ℝ)+1) ≤ 2*√p := by
      rw [← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (by linarith)
    calc
      _ ≤ 2*p*(2*√p) := by gcongr
      _ = _ := by ring
  have hlr : log (((p:ℝ)+1)^3) ≤ 6 * log p := by
    have h : (p:ℝ)+1 ≤ (p:ℝ)^2 := by nlinarith
    have h' := log_le_log (by positivity) h
    rw [log_pow] at h' ⊢
    push_cast at *
    linarith
  have hl0 := log_nonneg (one_le_pow₀ (show 1 ≤ (p:ℝ)+1 by linarith) (n := 3))
  have he : 1 ≤ (p:ℝ) * √p * log p ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
      (Real.one_le_sqrt.mpr (by linarith))) (one_le_pow₀ hl)
  have hpow := (div_lt_iff₀ (rpow_pos_of_pos hp0 (1/4:ℝ))).mp hp
  have hs : 866 * log p ^ 2 ≤ (p:ℝ) ^ (1/4:ℝ) := by linarith
  calc
    _ ≤ 2 + 6 * (4 * p * √p) * (6 * log p)^2 := by unfold loss; gcongr
    _ ≤ (p:ℝ) * √p * (866 * log p ^ 2) := by linarith
    _ ≤ (p:ℝ) * √p * (p:ℝ) ^ (1/4:ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [sqrt_eq_rpow, mul_assoc, ← rpow_add hp0, mul_comm, ← rpow_add_one hp0.ne', rpow_def_of_pos hp0]
      congr 1
      ring

theorem local_count (h : SchoenfeldInput) {p : ℕ} (hp : 5 ≤ p)
    (S : Finset ℕ) (hh : S ⊆ children p) {H : ℝ} (hH : 0 ≤ H)
    (hd : ∀ q ∈ S, ∀ r ∈ S, (r : ℝ)-q ≤ H+1) :
    S.card * (3 * log p) ≤ H + loss p := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact add_nonneg hH loss_pos.le
  let l := S.min' hS - 1
  let u := S.max' hS
  have hmin := (mem_children.mp (hh (S.min'_mem hS))).2.1
  have hul : p^3 ≤ l := by unfold l; omega
  have hlu : l ≤ u := by
    exact (Nat.sub_le _ _).trans (S.min'_le _ (S.max'_mem hS))
  have hu : u ≤ (p+1)^3 := (mem_children.mp (hh (S.max'_mem hS))).2.2.le
  have hp5 : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hl : (p:ℝ)^3 ≤ l := by exact_mod_cast hul
  have hu' : (u:ℝ) ≤ ((p:ℝ)+1)^3 := by exact_mod_cast hu
  have hx : 366/5 ≤ (l:ℝ) :=
    le_trans (by norm_num : 366/5 ≤ (5:ℝ)^3) ((pow_le_pow_left₀ (by norm_num) hp5 _).trans hl)
  have hc : S ⊆ intervalPrimes l u := by
    intro q hq
    have hq' := S.min'_le q hq
    have hpos := (mem_children.mp (hh hq)).1
    simp only [intervalPrimes, Nat.floor_natCast, Finset.mem_sdiff, Nat.mem_primesLE]
    exact ⟨⟨S.le_max' q hq,hpos⟩, fun h => by unfold l at h; have := h.1; omega⟩
  have hlog : 3 * log p ≤ log l := by
    simpa using log_le_log (pow_pos hp0 3) hl
  have hld := hd _ (S.min'_mem hS) _ (S.max'_mem hS)
  have hdiff : (u:ℝ) - l ≤ H+2 := by
    have hmin1 : 1 ≤ S.min' hS := by omega
    unfold l u
    rw [Nat.cast_sub hmin1, Nat.cast_one]
    linarith
  have hlu' : (l:ℝ) ≤ u := by exact_mod_cast hlu
  have hu0 : 0 < (u:ℝ) := by linarith
  have hlogu : 0 ≤ log u := log_nonneg (by linarith)
  have hlogp := log_nonneg (show (1:ℝ) ≤ p by linarith)
  calc
    _ ≤ (intervalPrimes l u).card * log l :=
      mul_le_mul (by exact_mod_cast Finset.card_le_card hc) hlog (by positivity) (by positivity)
    _ ≤ _ := (log_weight_bounds (by linarith) hlu').1
    _ ≤ (u:ℝ)-l + 6 * √u * (log u)^2 := by linarith [(abs_le.mp (theta_interval h hx hlu')).2]
    _ ≤ H+2 + 6 * √(((p:ℝ)+1)^3) * (log (((p:ℝ)+1)^3))^2 := by gcongr
    _ = H + loss p := by unfold loss; ring

theorem sieve_count :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ (p : ℕ) (S : Finset ℕ), S ⊆ children p →
      ∀ H : ℝ, H₀ ≤ H → (∀ q ∈ S, ∀ r ∈ S, (r:ℝ)-q ≤ H+1) →
      S.card * log H ≤ 18 * H := by
  obtain ⟨X,hX,h⟩ := MillsRigidity.primeDiameter
  refine ⟨X,hX,fun p S hs H hh hd => ?_⟩
  have hh' := hX.trans hh
  have ht := h (H+1) (by linarith) S (fun _ hq => (mem_children.mp (hs hq)).1)
    (fun r hr q hq => hd q hq r hr)
  exact le_trans (mul_le_mul_of_nonneg_left (log_le_log (by linarith) (lt_add_one H).le)
    (Nat.cast_nonneg _)) (by linarith)

end MillsMeasure
