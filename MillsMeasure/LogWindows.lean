module

public import MillsMeasure.Prune
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Counting poor parents by integrating on disjoint windows in logarithmic coordinates. -/

@[expose] public noncomputable section
open Real Filter Set MeasureTheory
namespace MillsMeasure.Prune

variable {c Y : ℝ}

private theorem log_window_gap (hc : 1 < c) {x y : ℝ}
    (hx : 0 < x) (hxy : x+1 ≤ y) (hy : y < 2*Y) :
    log (x^c) + 1/(64*Y) ≤ log (y^c) := by
  have hy0 : 0 < y := by linarith
  have h : 1/(64*Y) ≤ 1/y :=
    one_div_le_one_div_of_le hy0 (by linarith)
  have hlog := log_le_sub_one_of_pos (div_pos hx hy0)
  rw [log_div hx.ne' hy0.ne'] at hlog
  have hm : x/y + 1/y ≤ 1 := by
    rw [← add_div, div_le_iff₀ hy0, one_mul]
    exact hxy
  rw [log_rpow hx, log_rpow hy0]
  nlinarith [log_le_log hx (show x ≤ y by linarith)]

/-- Every selected parent contributes on an interval of length `1/(64Y)`.
The intervals are disjoint even if the indices include consecutive integers. -/
theorem log_windows (hc : 1 < c) (ht : c ≤ 2) (hy : 2 ≤ Y)
    (S : Finset ℕ) (hs : ∀ p ∈ S, Y ≤ p ∧ (p:ℝ) < 2*Y)
    (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hl : ∀ p ∈ S, ∀ t : ℝ, log ((p:ℝ)^c) ≤ t →
      t ≤ log ((p:ℝ)^c) + 1/(64*Y) → exp t / 4 ≤ f t) :
    (S.card:ℝ) * (Y^c / (256*Y)) ≤ ∫ t in log (Y^c)..(log (Y^c)+3), f t := by
  let H := 1/(64*Y)
  let I (p : ℕ) := Ioc (log ((p:ℝ)^c)) (log ((p:ℝ)^c)+H)
  have hy0 : 0 < Y := by linarith
  have hH : 0 < H := by unfold H; positivity
  have hH' : H ≤ 1 := (div_le_iff₀ (by positivity : 0 < 64*Y)).mpr (by linarith)
  have hi (p : ℕ) (hp : p ∈ S) : I p ⊆ Ioc (log (Y^c)) (log (Y^c)+3) := by
    obtain ⟨h₁,h₂⟩ := hs p hp
    have hp0 := hy0.trans_le h₁
    refine Ioc_subset_Ioc (log_le_log (rpow_pos_of_pos hy0 _)
      (rpow_le_rpow hy0.le h₁ (by linarith))) ?_
    have hu := log_le_log hp0 h₂.le
    rw [log_mul (by norm_num) hy0.ne'] at hu
    rw [log_rpow hp0, log_rpow hy0]
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ c by linarith),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ c by linarith),ht,hH']
  have hd (p q : ℕ) (hp : p ∈ S) (hq : q ∈ S) (hpq : p < q) :
      Disjoint (I p) (I q) := by
    have hgap := log_window_gap hc (hy0.trans_le (hs p hp).1)
      (by exact_mod_cast hpq : (p:ℝ)+1 ≤ q) (hs q hq).2
    exact Set.disjoint_left.mpr fun _ hx hx' => (hx.2.trans hgap).not_gt hx'.1
  have hpair : (S : Set ℕ).Pairwise (Function.onFun Disjoint I) := by
    intro p hp q hq hne
    rcases hne.lt_or_gt with h|h
    · exact hd p q hp hq h
    · exact (hd q p hq hp h).symm
  have hint : IntegrableOn f (Ioc (log (Y^c)) (log (Y^c)+3)) volume :=
    hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint' (p : ℕ) (hp : p ∈ S) := hint.mono_set (hi p hp)
  rw [intervalIntegral.integral_of_le (by linarith : log (Y^c) ≤ log (Y^c)+3)]
  calc
    _ = ∑ _p ∈ S, Y^c / (256*Y) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ S, ∫ t in I p, f t := by
      apply Finset.sum_le_sum
      intro p hp
      have hconst : IntegrableOn (fun _ => Y^c/4) (I p) volume :=
        integrableOn_const (by unfold I; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      have hm : ∀ t ∈ I p, Y^c / 4 ≤ f t := by
        intro t ht'
        have hpow := rpow_le_rpow hy0.le (hs p hp).1 (by linarith : 0 ≤ c)
        have hexp := exp_le_exp.mpr ht'.1.le
        rw [exp_log (rpow_pos_of_pos (hy0.trans_le (hs p hp).1) _)] at hexp
        exact (div_le_div_of_nonneg_right (hpow.trans hexp) (by norm_num)).trans
          (hl p hp t ht'.1.le ht'.2)
      have hle := setIntegral_mono_on hconst (hint' p hp) measurableSet_Ioc hm
      rw [setIntegral_const, volume_real_Ioc, add_sub_cancel_left, max_eq_left hH.le, smul_eq_mul] at hle
      convert hle using 1
      unfold H
      ring
    _ = ∫ t in ⋃ p ∈ S, I p, f t :=
      (integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) hpair hint').symm
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall hn)
      (Eventually.of_forall fun _ h => iUnion₂_subset hi h)

end MillsMeasure.Prune
