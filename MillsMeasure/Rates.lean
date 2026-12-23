module

public import MillsMeasure.Threshold

/-! Uniform geometric majorants after multiplication by the Fourier weight. -/
@[expose] public noncomputable section
open Real Filter
namespace MillsMeasure

def slack (α : ℝ) := (δ - (1+δ)*α)/3

theorem slack_bounds {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) :
    0 < slack α ∧ slack α ≤ 1 ∧ -1/3 + 2*α + slack α ≤ -slack α := by
  unfold slack δ
  constructor
  · linarith
  constructor <;> linarith

theorem scaled_transition {p m t y α : ℝ} (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hm' : m ≤ p^(slack α)) (ht : 0 ≤ t) (hy : 0 ≤ y) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hl : t ≤ threshold m p → y ≤ 18000000 * edge m p * p^(-δ+slack α))
    (hh : t*y ≤ 8*p*p^(slack α)) :
    y*(1+t)^α ≤ 36000000*p^(-slack α) := by
  let e := slack α
  have hp₀ := one_pos.trans_le hp
  have hm₀ := one_pos.trans_le hm
  have he := edge_pos m hp₀
  have hk : t*y ≤ 18000000 * edge m p * p^(-δ+e) * threshold m p := by
    refine hh.trans ?_
    rw [threshold]
    calc
      _ ≤ 18000000*m*(p*p^e) := by
        unfold e
        nlinarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ p*p^(slack α)),
          (by positivity : 0 < p*p^(slack α))]
      _ = 18000000*m*(p^(-δ+e)*p^(1+δ)) := by
        rw [← rpow_add hp₀,show -δ+e+(1+δ)=1+e by ring,rpow_add hp₀,rpow_one]
      _ = _ := by field_simp
  refine (transition ha ha' ht (threshold_one hm hp) hy hl hk).trans ?_
  calc
    _ = 36000000 * p^(-δ+e) * (edge m p * threshold m p ^ α) := by unfold e; ring
    _ ≤ 36000000 * p^(-δ+e) * (p^e * p^((1+δ)*α)) :=
      mul_le_mul_of_nonneg_left ((threshold_bound hm hp ha').trans
        (mul_le_mul_of_nonneg_right hm' (by positivity))) (by positivity)
    _ = _ := by
      rw [mul_assoc,← rpow_add hp₀,← rpow_add hp₀]
      congr 2
      unfold e slack
      ring

theorem eventual_R_double {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ p : ℝ in atTop, R (log (2*p)) ≤ 2*p^ε := by
  have h := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [h.eventually (eventually_R he),eventually_gt_atTop 0] with p hp hp'
  refine hp.trans ?_
  rw [id,mul_rpow (by norm_num) hp'.le]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num) he') (by positivity)

theorem change_high {S : Set ℝ} (hs : SchoenfeldInput) (h : S ⊆ K) (j l : ℕ) (ξ : ℝ) :
    |ξ| * ‖changeBlock S j l ξ‖ ≤ 4*2^l*R (log (2*2^l)) := by
  have h₁ := (block_estimates (j := j+1) (n := j+1) (g := id)
    (Or.inl ⟨rfl,rfl⟩) hs h l ξ).2
  have h₂ := (block_estimates (j := j) (n := j+1) (g := parent)
    (Or.inr ⟨rfl,rfl⟩) hs h l ξ).2
  rw [changeBlock]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans ?_
  rw [mul_add]
  linarith

theorem change_tail (hs : SchoenfeldInput) {α : ℝ} (ha : 0 < α) (ha' : α < 1/37) :
    ∀ᶠ l : ℕ in atTop, ∀ (S : Set ℝ) (k : ℕ), Starts S k → ∀ j : ℕ, k ≤ j →
      ∀ ξ : ℝ, ‖changeBlock S j l ξ‖ * (1+|ξ|)^α ≤
        36000000 * ((2:ℝ)^l)^(-slack α) := by
  obtain ⟨he,he',_⟩ := slack_bounds ha ha'
  have ht : Tendsto (fun l : ℕ => (2:ℝ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hn : Tendsto (fun l : ℕ => (2:ℕ)^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventual_R_double he he'),
    ht.eventually (eventually_log_power (3/log 2) he),hn.eventually (moderate hs he)]
    with l hr hm hb S k h j hj ξ
  have hp : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  rcases scale_or_zero h.admissible.subset hs j l with ht' | ht'
  swap
  · rw [ht',norm_zero,zero_mul]; positivity
  push_cast at ht'
  rw [change_abs]
  refine scaled_transition hp (exp_ge_one _) (ht'.trans hm) (abs_nonneg _) (norm_nonneg _)
    ha.le (by linarith) ?_ ?_
  · intro ht
    have he := (frequency_iff (exp_ge_one (j+1)) hp).mp ht
    have hu := hb l rfl S k h j hj |ξ| (abs_nonneg _) (by simpa [frequency] using he)
    simpa using hu
  · have hh := change_high hs h.admissible.subset j l |ξ|
    rw [abs_abs] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (by ring))

end MillsMeasure
