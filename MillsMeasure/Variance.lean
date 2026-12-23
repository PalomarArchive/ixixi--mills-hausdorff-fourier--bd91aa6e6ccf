module

public import MillsMeasure.Prune
public import MillsMeasure.PrimeBranching
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A sufficient second moment estimate for pruning. The estimate itself
is an input. We use the relative intervals in Cully-Hugill and Dudek, Theorem 1. -/
@[expose] public noncomputable section
open Real Filter Set MillsRigidity Chebyshev MeasureTheory
open scoped Topology
namespace MillsMeasure.Prune

def deviation (δ x : ℝ) : ℝ := (theta (x + δ*x) - theta x - δ*x)^2

/-- Cully-Hugill and Dudek, arXiv:2206.00433v2, Theorem 1. -/
def RelativeEstimate : Prop :=
  ∀ X : ℝ, 10^8 ≤ X → ∀ δ : ℝ, 0 < δ → δ ≤ 1/10^8 →
    (∫ x in Ioc 1 X, deviation δ x) < 202*δ*X^2*(log X)^2

private theorem integrable {X δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (deviation δ) (Ioc 1 X) := by
  have hm : Measurable (deviation δ) := by
    have hm := theta_mono.measurable
    unfold deviation
    fun_prop
  have hconst : IntegrableOn (fun _ => (theta (X+δ*X)+δ*X)^2) (Ioc 1 X) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  refine Integrable.mono' hconst hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  unfold deviation
  have h1 := mul_le_mul_of_nonneg_left hx.2 hδ.le
  have h2 := mul_pos hδ (zero_lt_one.trans hx.1)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply sq_le_sq'
  · linarith [theta_mono (show x ≤ x+δ*x by linarith),theta_nonneg (X+δ*X)]
  · linarith [theta_mono (add_le_add hx.2 h1),theta_nonneg x]

variable {c Y : ℝ}

private theorem large_parent {p : ℕ} (hc : 1 < c) (ht : c ≤ 2)
    (hy : 2 ≤ Y) (h9 : 2 < Y^(c-1)) (hp : Y ≤ p) (hp' : (p:ℝ) < 2*Y) :
    let H := Y^(c-1)/4
    let P := (p:ℝ)^c
    P + 2*H + 1 < (p+1:ℝ)^c ∧ P + 2*H ≤ 2*P ∧
    (p:ℝ)^(c-1) ≤ 8*H ∧ P + H ≤ 8*Y^c := by
  have h0 : 0 < Y := by linarith
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 := one_pos.trans hp1
  have hh : Y^(c-1) ≤ (p:ℝ)^(c-1) :=
    rpow_le_rpow h0.le hp (by linarith)
  have h1 := rpow_le_rpow hp0.le hp'.le (show 0 ≤ c-1 by linarith)
  have h2 := rpow_le_rpow hp0.le hp'.le (show 0 ≤ c by linarith)
  rw [Real.mul_rpow (by norm_num) h0.le] at h1 h2
  have h3 : (2:ℝ)^(c-1) ≤ 2 := rpow_le_self_of_one_le (by norm_num) (by linarith)
  have h4 : (2:ℝ)^c ≤ 4 :=
    (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht).trans (by norm_num)
  have h5 := rpow_le_rpow_of_exponent_le hp1.le (show c-1 ≤ c by linarith)
  have h6 := rpow_le_rpow_of_exponent_le (show 1 ≤ Y by linarith) (show c-1 ≤ c by linarith)
  dsimp
  refine ⟨?_,by linarith [rpow_pos_of_pos hp0 c],?_,?_⟩
  · have h7 := room_for_children hp0 hc.le
    have h8 : 1 < (p:ℝ)^(c-1) := one_lt_rpow hp1 (by linarith)
    nlinarith [mul_pos (sub_pos.mpr hc) (rpow_pos_of_pos hp0 (c-1))]
  · linarith [mul_le_mul_of_nonneg_right h3 (rpow_pos_of_pos h0 (c-1)).le]
  · linarith [mul_le_mul_of_nonneg_right h4 (rpow_pos_of_pos h0 c).le,
      rpow_pos_of_pos h0 c]

private theorem miss {p : ℕ} (hc : 1 < c) (ht : c ≤ 2)
    (hy : 2 ≤ Y) (h9 : 2 < Y^(c-1)) (hp : Y ≤ p) (hp' : (p:ℝ) < 2*Y)
    (hg : ¬ Good c 64 p) :
    let H := Y^(c-1)/4
    ∀ x ∈ Ioc ((p:ℝ)^c) ((p:ℝ)^c+H), H^2/256 ≤ deviation (H/(8*Y^c)) x := by
  intro H x hx
  obtain ⟨hroom,hsize,hwidth,hu⟩ := large_parent hc ht hy h9 hp hp'
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 := one_pos.trans hp1
  have hx0 := (rpow_pos_of_pos hp0 c).trans hx.1
  have hH : 0 < H := by unfold H; linarith
  have htop : x+H ≤ (p:ℝ)^c+2*H := by linarith [hx.2]
  have hbad : theta (x+H) - theta x < H/16 := by
    by_contra! h
    apply hg
    let S := intervalPrimes x (x+H)
    have hl : log (x+H) ≤ 4*log p := by
      have h1 := log_le_log (add_pos hx0 hH)
        ((htop.trans hsize).trans (mul_le_mul_of_nonneg_right
          (hy.trans hp) (rpow_pos_of_pos hp0 c).le))
      rw [log_mul hp0.ne' (rpow_pos_of_pos hp0 _).ne',log_rpow hp0] at h1
      nlinarith [log_pos hp1]
    refine ⟨S,?_,?_⟩
    · have h1 : H/16 ≤ S.card * (4*log p) :=
        (h.trans (log_weight_bounds hx0 (by linarith : x ≤ x+H)).2).trans
          (mul_le_mul_of_nonneg_left hl (by positivity))
      change (p:ℝ)^(c-1) ≤ 8*H at hwidth
      linarith only [h1,hwidth]
    intro q hq
    obtain ⟨hu,hs⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨h2,hpr⟩ := Nat.mem_primesLE.mp hu
    have h1 : x < q := Nat.lt_of_floor_lt
      (lt_of_not_ge fun hle => hs (Nat.mem_primesLE.mpr ⟨hle,hpr⟩))
    have h3 := (Nat.le_floor_iff (add_pos hx0 hH).le).mp h2
    exact ⟨hpr,(hx.1.trans h1).le,h3.trans (htop.trans hsize),by unfold H at htop h3; linarith⟩
  have hpY : 0 < Y := by linarith
  have hyc := rpow_pos_of_pos hpY c
  let δ := H/(8*Y^c)
  have hlo : Y^c ≤ x := (rpow_le_rpow hpY.le hp (by linarith : 0 ≤ c)).trans hx.1.le
  have hhi : x ≤ 8*Y^c := hx.2.trans hu
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ*(8*Y^c) = H := div_mul_cancel₀ _ (by positivity)
  have h1 : H/8 ≤ δ*x := by linarith [mul_le_mul_of_nonneg_left hlo hδ.le]
  have h2 := theta_mono (show x+δ*x ≤ x+H by
    linarith [mul_le_mul_of_nonneg_left hhi hδ.le])
  change H^2/256 ≤ (theta (x+δ*x)-theta x-δ*x)^2
  have h3 : theta (x+δ*x)-theta x-δ*x ≤ -(H/16) := by linarith
  nlinarith [sq_nonneg (theta (x+δ*x)-theta x-δ*x+H/16)]

theorem variance_lower (hc : 1 < c) (ht : c ≤ 2)
    (hy : 2 ≤ Y) (h9 : 2 < Y^(c-1))
    (S : Finset ℕ) (hs : ∀ p ∈ S, ¬ Good c 64 p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) :
    let H := Y^(c-1)/4
    (S.card:ℝ) * (H^3/256) ≤ ∫ x in Ioc 1 (8*Y^c), deviation (H/(8*Y^c)) x := by
  intro H
  let I (p : ℕ) := Ioc ((p:ℝ)^c) ((p:ℝ)^c+H)
  have hH : 0 < H := by unfold H; linarith
  have hpY : 0 < Y := by linarith
  have hint := integrable (X := 8*Y^c) (show 0 < H/(8*Y^c) by positivity)
  have hi (p : ℕ) (hp : p ∈ S) : I p ⊆ Ioc 1 (8*Y^c) := by
    obtain ⟨_,h₁,h₂⟩ := hs p hp
    exact Ioc_subset_Ioc (one_le_rpow (by linarith) (by linarith))
      (large_parent hc ht hy h9 h₁ h₂).2.2.2
  have hd (p q : ℕ) (hp : p ∈ S) (hpq : p < q) : Disjoint (I p) (I q) := by
    obtain ⟨_,h₁,h₂⟩ := hs p hp
    have hr := (large_parent hc ht hy h9 h₁ h₂).1
    have hr' := rpow_le_rpow (by positivity : (0:ℝ) ≤ p+1)
      (by exact_mod_cast hpq : (p:ℝ)+1 ≤ q) (by linarith : 0 ≤ c)
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hh : (p:ℝ)^c+H < (q:ℝ)^c := by unfold H; linarith
    exact (hx.2.trans hh.le).not_gt hx'.1
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Disjoint I) := by
    intro p hp q hq hne
    rcases hne.lt_or_gt with h|h
    · exact hd p q hp h
    · exact (hd q p hq h).symm
  have hint' (p : ℕ) (hp : p ∈ S) := hint.mono_set (hi p hp)
  calc
    _ = ∑ _p ∈ S, H^3/256 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, ∫ x in I p, deviation (H/(8*Y^c)) x := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hg,h₁,h₂⟩ := hs p hp
      have hconst : IntegrableOn (fun _ => H^2/256) (I p) volume :=
        integrableOn_const (by unfold I; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hm := setIntegral_mono_on hconst (hint' p hp) measurableSet_Ioc
        (miss hc ht hy h9 h₁ h₂ hg)
      rw [setIntegral_const, volume_real_Ioc,add_sub_cancel_left,max_eq_left hH.le,smul_eq_mul] at hm
      linarith
    _ = ∫ x in ⋃ p ∈ S, I p, deviation (H/(8*Y^c)) x :=
      (integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hpair hint').symm
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ h => iUnion₂_subset hi h)

/-- The only analytic input for smaller bases in this reduction. -/
def ShortVariance (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, let H := Y^(c-1)/4
    (∫ x in Ioc 1 (8*Y^c), deviation (H/(8*Y^c)) x) ≤ C*Y^c*H*(log Y)^2

theorem fewPoor_of_variance (hc : 1 < c) (ht : c ≤ 2) (hv : ShortVariance c) :
    FewPoor c 64 := by
  obtain ⟨C,hC,hv⟩ := hv
  let b := (c-1)/2
  have hb : 0 < b := by unfold b; linarith
  have hlog : Tendsto (fun Y : ℝ => log Y ^ 2 / Y^b) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 hb).tendsto_div_nhds_zero
  refine ⟨1-b,4096*C,by unfold b; linarith,by linarith,by positivity,?_⟩
  filter_upwards [hv, eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < c-1)).eventually (eventually_gt_atTop 2),
    hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with Y hV hy h9 hL S hs
  have hp : 0 < Y := by linarith
  have hl := (div_lt_iff₀ (rpow_pos_of_pos hp b)).mp hL
  rw [one_mul] at hl
  let H := Y^(c-1)/4
  have hH : 0 < H := by unfold H; positivity
  apply le_of_mul_le_mul_right _ (show 0 < H^3/256 by positivity)
  calc
    _ ≤ C*Y^c*H*(log Y)^2 :=
      (variance_lower hc ht hy h9 S fun p hp => (hs p hp).2).trans hV
    _ ≤ C*Y^c*H*Y^b := mul_le_mul_of_nonneg_left hl.le (by positivity)
    _ = 4096*C*Y^(1-b)*(H^3/256) := by
      have he : Y^c*Y^b = Y^(1-b)*(Y^(c-1))^2 := by
        rw [← rpow_add hp,← rpow_mul_natCast hp.le,← rpow_add hp]
        congr 1
        unfold b
        push_cast
        ring
      unfold H
      linear_combination C*(Y^(c-1)/4) * he


theorem shortVariance_of_relative (hc : 1 < c) (ht : c ≤ 2) (h : RelativeEstimate) :
    ShortVariance c := by
  refine ⟨202*8*9, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (10^8:ℝ)] with Y hy
  intro H
  have hp : 0 < Y := by linarith
  have h1 : 1 < Y := by linarith
  have hX : Y ≤ Y^c := self_le_rpow_of_one_le h1.le hc.le
  have hH : 0 < H := by unfold H; positivity
  have hd : H/(8*Y^c) ≤ 1/10^8 := by
    unfold H
    rw [rpow_sub hp,rpow_one]
    field_simp
    linarith
  have hi := h (8*Y^c) (by linarith) _ (by positivity) hd
  have hl : log (8*Y^c) ≤ 3*log Y := by
    rw [log_mul (by norm_num) (by positivity),log_rpow hp]
    nlinarith [log_le_log (by norm_num : (0:ℝ) < 8) (by linarith : 8 ≤ Y),log_pos h1]
  refine hi.le.trans ?_
  calc
    _ ≤ 202*(H/(8*Y^c))*(8*Y^c)^2*(3*log Y)^2 := by
      have hh : 0 ≤ log (8*Y^c) := log_nonneg (by linarith)
      gcongr
    _ = _ := by field_simp; ring

end MillsMeasure.Prune
