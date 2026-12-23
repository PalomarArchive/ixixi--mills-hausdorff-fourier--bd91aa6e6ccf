module

public import MillsMeasure.Weight

/-! Quantitative branching. There is one threshold for *all* exponents. -/
@[expose] public noncomputable section
open Real Filter Finset
open scoped Topology
namespace MillsMeasure

/-- One-step relative error parameter. Its value decreases by at least a
factor of nine in one step. -/
def err (p : ℝ) : ℝ := 1 / (log p)^2

theorem err_nonneg (p : ℝ) : 0 ≤ err p := by unfold err; positivity

theorem err_child {p q : ℝ} (hp : 1 < p) (h : p^3 ≤ q) :
    err q ≤ err p / 9 := by
  have ht := log_le_log (pow_pos (one_pos.trans hp) 3) h
  rw [log_pow, Nat.cast_ofNat] at ht
  have := log_pos hp
  unfold err
  calc
    _ ≤ 1 / (3 * log p)^2 := by gcongr
    _ = _ := by ring

private theorem eventually_small :
    ∀ᶠ p : ℝ in atTop, 3 ≤ p ∧ 1 ≤ log p ∧ p + 1 ≤ p * (1 + err p) ∧
      6 * √((p+1)^3) * (log ((p+1)^3))^2 ≤ p^2 * err p := by
  have ht : Tendsto (fun p : ℝ => log p ^ 4 / √p) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 4 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
  have ht' : Tendsto (fun p : ℝ => log p ^ 2 / p) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (3 : ℝ), ht.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/864 by norm_num)), ht'.eventually (gt_mem_nhds zero_lt_one)] with p hp ha hb
  have hp0 : 0 < p := by linarith
  have hl := (le_log_iff_exp_le hp0).mpr (exp_one_lt_three.le.trans hp)
  have hp1 : p + 1 ≤ 2*p := by linarith
  have hs : p + 1 ≤ p * (1 + err p) := by
    have hh := (div_lt_iff₀ hp0).mp hb
    rw [mul_add, mul_one, err, ← mul_div_assoc, mul_one]
    exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr (by linarith)) p
  refine ⟨hp,hl,hs,?_⟩
  have hsr : √((p+1)^3) ≤ 4 * p * √p := by
    rw [show (p+1)^3 = (p+1)^2 * (p+1) by ring, sqrt_mul (by positivity), sqrt_sq (by positivity)]
    have h : √(p+1) ≤ 2*√p := by
      rw [← sqrt_sq (show (0:ℝ) ≤ 2 by norm_num), ← sqrt_mul (by positivity)]
      exact sqrt_le_sqrt (by linarith)
    calc
      _ ≤ 2*p*(2*√p) := by gcongr
      _ = _ := by ring
  have hlr : log ((p+1)^3) ≤ 6 * log p := by
    have h : p+1 ≤ p^2 := by nlinarith
    have h' := log_le_log (by positivity) h
    rw [log_pow] at h' ⊢
    push_cast at *
    linarith
  have hl0 := log_nonneg (one_le_pow₀ (show 1 ≤ p+1 by linarith) (n := 3))
  calc
    _ ≤ 6 * (4 * p * √p) * (6 * log p)^2 := by gcongr
    _ ≤ _ := by
      have h := (div_lt_iff₀ (by positivity : 0 < √p)).mp ha
      change log p ^ 4 < 1 / 864 * √p at h
      have hh := mul_le_mul_of_nonneg_right (show 864 * log p ^ 4 ≤ √p by linarith)
        (show 0 ≤ p*√p by positivity)
      unfold err
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [congrArg (fun x => p*x) (sq_sqrt hp0.le)]

/-- Quantitative form of the number of children. Both sides have leading
constant one, with a summable relative error along every branch. -/
theorem child_count (h : SchoenfeldInput) :
    ∀ᶠ p : ℕ in atTop, (p:ℝ)^2 ≤ (1+err p)^2 * ((children p).card * log p) ∧
      (children p).card * log p ≤ (1+err p)^3 * (p:ℝ)^2 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually eventually_small, eventually_ge_atTop 5] with p hp hp5
  obtain ⟨h3, hL, hs, he⟩ := hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have h1 : 1 ≤ (p:ℝ) := by linarith
  have hi : 1 ≤ 1 + err p := le_add_of_nonneg_right (err_nonneg _)
  have he1 : err p ≤ 1 := div_le_self zero_le_one (one_le_pow₀ hL)
  have hx : 366 / 5 ≤ (p:ℝ)^3 := by

    exact le_trans (by norm_num : (366:ℝ)/5 ≤ 5^3) (by gcongr; exact_mod_cast hp5)
  have hxy : (p:ℝ)^3 ≤ ((p:ℝ)+1)^3 := by gcongr; linarith
  have ht := abs_le.mp (theta_interval h hx hxy)
  obtain ⟨ha,hb⟩ := log_weight_bounds (pow_pos hp0 3) hxy
  change ((children p).card : ℝ) * _ ≤ _ at ha
  change _ ≤ ((children p).card : ℝ) * _ at hb
  rw [log_pow, Nat.cast_ofNat] at ha hb
  have hlog : log ((p:ℝ)+1) ≤ log p * (1 + err p) := by
    have ht' := log_le_log (by positivity) hs
    rw [log_mul hp0.ne' (by positivity)] at ht'
    nlinarith [log_le_sub_one_of_pos (show 0 < 1 + err p by linarith), err_nonneg p]
  have hpos := err_nonneg p
  constructor
  · have hlow : 3*(p:ℝ)^2 ≤ (1+err p) * (3*(p:ℝ)^2 - (p:ℝ)^2 * err p) := by
      have hs' : 0 ≤ (p:ℝ)^2 * err p * (2 - err p) := by
        have : 0 ≤ 2 - err p := by linarith
        positivity
      linarith
    have hlow' : 3*(p:ℝ)^2 - (p:ℝ)^2 * err p ≤
        (children p).card * (3 * (log p * (1 + err p))) := by
      apply le_trans _ (hb.trans (by gcongr))
      linarith
    linarith [hlow.trans (mul_le_mul_of_nonneg_left hlow' (by positivity))]
  · have hup : ((p:ℝ)+1)^3 - (p:ℝ)^3 ≤ 3*((p:ℝ)*(1+err p))^2 := by
      refine le_trans (b := 3*((p:ℝ)+1)^2) (by linarith) (by gcongr)
    have hup' : 3*((p:ℝ)*(1+err p))^2 + (p:ℝ)^2 * err p ≤
        3 * ((1+err p)^3 * (p:ℝ)^2) := by
      have hs' : 0 ≤ (p:ℝ)^2 * err p * (2 + 6*err p + 3*(err p)^2) := by positivity
      linarith
    linarith

theorem sum_child_weight (h : SchoenfeldInput) :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℝ, 1 ≤ m →
      weight m p ≤ exp (8 * err p) * ∑ q ∈ children p, weight (3*m) q ∧
      (∑ q ∈ children p, weight (3*m) q) ≤ exp (8 * err p) * weight m p := by
  filter_upwards [child_count h, tendsto_natCast_atTop_atTop.eventually eventually_small]
    with p hc hp
  obtain ⟨h3, hL, hs, -⟩ := hp
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 := one_pos.trans hp1
  let F := 1 + err p
  have hF : 1 ≤ F := le_add_of_nonneg_right (err_nonneg p)
  have hF0 := one_pos.trans_le hF
  have hF8 : F ^ 8 ≤ exp (8 * err p) := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ hF0.le (by unfold F; linarith [add_one_le_exp (err p)]) _
  intro m hm
  have hw := weight_pos (one_pos.trans_le hm) hp1
  have hq (q : ℕ) (hqc : q ∈ children p) := by
    obtain ⟨-, hl, hu⟩ := mem_children.mp hqc
    exact child_weight_bounds hm hp1 hL (q := (q:ℝ)) (by exact_mod_cast hl.le)
      (by exact_mod_cast hu) hF hs
  have hW : 0 ≤ ∑ q ∈ children p, weight (3*m) q := by
    refine sum_nonneg fun q hq' => (weight_pos (by linarith) ?_).le
    exact_mod_cast (mem_children.mp hq').1.one_lt
  constructor
  · have hl := sum_le_sum fun q (hq' : q ∈ children p) => (hq q hq').1
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at hl
    calc
      _ = ((p:ℝ)^2) * (weight m p / (p:ℝ)^2) := by field_simp
      _ ≤ F^2 * ((children p).card * log p) * (weight m p / (p:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hc.1 (by positivity)
      _ = F^2 * ((children p).card * (weight m p * (log p / (p:ℝ)^2))) := by ring
      _ ≤ F^2 * (F^4 * ∑ q ∈ children p, weight (3*m) q) := by gcongr
      _ = F^6 * (∑ q ∈ children p, weight (3*m) q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hF (by decide : 6 ≤ 8)).trans hF8) hW
  · have hu := sum_le_sum fun q (hq' : q ∈ children p) => (hq q hq').2
    rw [sum_const, nsmul_eq_mul] at hu
    refine hu.trans ?_
    calc
      _ = ((children p).card * log p) * (F^5 * weight m p / (p:ℝ)^2) := by ring
      _ ≤ F^3 * (p:ℝ)^2 * (F^5 * weight m p / (p:ℝ)^2) :=
        mul_le_mul_of_nonneg_right hc.2 (by positivity)
      _ = F^8 * weight m p := by field_simp
      _ ≤ _ := by gcongr

end MillsMeasure
