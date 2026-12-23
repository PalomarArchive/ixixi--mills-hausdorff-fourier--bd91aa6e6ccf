module

public import MillsMeasure.DetectorSpectrum
public import MillsMeasure.TrivialBound
public import MillsMeasure.FrequencyMean
public import MillsMeasure.ZeroLocal
public import MillsMeasure.LogWindows
public import MillsMeasure.ZeroWeight
public import MillsMeasure.LocalKernel

/-! Poor parents in short intervals, directly from the smoothed explicit formula. -/
@[expose] public noncomputable section
open Real Filter Sidon RiemannGaussian MillsRigidity
namespace MillsMeasure.Prune

private theorem trivial_small (n : ℕ) {Y t : ℝ} (hy : 2 ≤ Y)
    (hy' : 8 * π^2 * 20^2 ≤ Y) (ht : Y ≤ exp t) :
    let h := 1 / (20*Y)
    ‖spectralSmoothing n h RosserSchoenfeldTrivialPrimitive.value t‖ ≤
      exp t * h^(n+2) / 8 := by
  intro h
  have hp : 0 < Y := by linarith
  have hh : 0 < h := by unfold h; positivity
  have h0 : 0 ≤ t := one_le_exp_iff.mp (by linarith)
  have he : exp (-2*t) ≤ 1/Y^2 := by
    rw [neg_mul,exp_neg,two_mul,exp_add,← pow_two,one_div]
    gcongr
  apply (trivial_bound n hh.le h0).trans
  calc
    _ ≤ 1 / Y^2 * (π^2 / 6 * h^n) := by gcongr
    _ = (8 * π^2 * 20^2 / 6) * h^(n+2) / 8 := by
      rw [pow_add]
      unfold h
      field_simp
    _ ≤ _ := by gcongr; linarith

private theorem detector_parameters {c Y C : ℝ} (hy : 2 ≤ Y)
    (hy' : 12 * 2^3 * (2*zeroMass) * 20^3 ≤ Y) :
    2 ≤ Y^4 ∧
    12 * 2^(1+2) * (2*zeroMass) ≤ (Y^4)^1 * (1 / (20 * Y))^(1+2) ∧
    10000 * (3 * (C * log (Y^4))) * (10^9 * (C * log (Y^4)) * Y) =
      (256*10000*3*10^9*16*C^2) * Y^(2-c) * (log Y)^2 * (Y^c / (256*Y)) := by
  have hp : 0 < Y := by linarith
  refine ⟨hy.trans (le_self_pow₀ (by linarith) (by decide)),?_,?_⟩
  · norm_num at hy' ⊢
    field_simp
    linarith
  · rw [log_pow, rpow_sub hp, Real.rpow_two]
    push_cast
    field_simp
    ring

/-- The dyadic estimate counts all integer parents, with an absolute
constant and a starting scale that can depend on the base. -/
theorem spectral_poor_count (rh : RiemannHypothesis) :
    ∃ D : ℝ, 0 < D ∧ ∀ {c : ℝ}, 1 < c → c ≤ 2 →
      ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ p ∈ S, ¬ Good c 60 p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
        (S.card:ℝ) ≤ D*Y^(2-c)*(log Y)^2 := by
  obtain ⟨C,hC,hlocal⟩ := zero_local
  refine ⟨256*10000*3*10^9*16*C^2,by positivity,?_⟩
  intro c hc ht
  filter_upwards [poor_kernel hc ht,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (8 * π^2 * 20^2),
    eventually_ge_atTop (12 * 2^3 * (2*zeroMass) * 20^3)] with Y hk hy hy' hy'' S hs
  obtain ⟨hT,htail,hbalance⟩ := detector_parameters (c := c) (C := C) hy hy''
  let T := Y^4
  have hp : 0 < Y := by linarith
  have hlog := log_pos (show 1 < T by unfold T; linarith)
  let h := 1 / (20 * Y)
  have hh : 0 < h := by unfold h; positivity
  have hw : ((1:ℝ)+2)*h ≤ 1 := by
    unfold h
    field_simp
    linarith
  let f := fun t : ℝ => ‖lowSum 1 h T t‖^2
  have hf : Continuous f := (continuous_finiteFrequencySum _ _ _).norm.pow 2
  have hl (p : ℕ) (hps : p ∈ S) (t : ℝ) (htl : log ((p:ℝ)^c) ≤ t)
      (htr : t ≤ log ((p:ℝ)^c) + 1/(64*Y)) : exp t / 4 ≤ f t := by
    obtain ⟨hg,hp1,hp2⟩ := hs p hps
    have hpl : 1 ≤ (p:ℝ) := by linarith
    have he : Y ≤ exp t :=
      (hp1.trans (self_le_rpow_of_one_le hpl hc.le)).trans
        ((log_le_iff_le_exp (by positivity)).mp htl)
    exact low_large rh 1 hh (one_le_exp_iff.mp (by linarith)) (by unfold T; positivity : 0 < T)
      (by simpa using hw) (trivial_small 1 hy hy' he) htail (hk p hp1 hp2 hg t htl htr)
  have hm := frequency_sharp (boundedNontrivialZeros T)
    (fun ρ => 3 * (analyticZetaZeroMultiplicity ρ : ℝ)) (fun ρ => (ρ:ℂ).im)
    (lowCoeff 1 h T) hT (show 0 < 3 * (C * log T) by positivity)
    (fun ρ hρ => (Complex.abs_im_le_norm _).trans (mem_boundedNontrivialZeros.mp hρ))
    (fun ρ _ => coeff_bound 1 hh (by simpa using hw) ρ) (by
      intro y hy s _ hs
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hlocal T hT y hy s hs) (by norm_num)) (log (Y^c))
  have hwgt := low_weight hy hT (show 0 < C * log T by positivity) (hlocal T hT)
  apply le_of_mul_le_mul_right _ (show 0 < Y^c / (256*Y) by positivity)
  refine (log_windows hc ht hy S (fun p h => (hs p h).2)
    f hf (fun t => sq_nonneg _) hl).trans (hm.trans ?_)
  exact (mul_le_mul_of_nonneg_left hwgt
    (show 0 ≤ 10000 * (3 * (C * log T)) by positivity)).trans_eq hbalance

theorem spectral_tree (rh : RiemannHypothesis) {c : ℝ} (hc : 1 < c) (ht : c ≤ 2) :
    Nonempty (PrimeTree c) := by
  obtain ⟨D,hD,hc'⟩ := spectral_poor_count rh
  apply tree_of_fewPoor hc (show (0:ℝ) < 60 by norm_num)
  let b := (c-1)/2
  have hb : 0 < b := by unfold b; linarith
  have hlog : Tendsto (fun Y : ℝ => log Y ^ 2 / Y^b) atTop (nhds 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 hb).tendsto_div_nhds_zero
  refine ⟨2-c+b,D,by linarith,by unfold b; linarith,hD,?_⟩
  filter_upwards [hc' hc ht,eventually_gt_atTop (0:ℝ),
    hlog.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with Y hY hy hL S hS
  have hl := (div_lt_iff₀ (rpow_pos_of_pos hy b)).mp hL
  rw [one_mul] at hl
  refine (hY S (fun p hp => (hS p hp).2)).trans ?_
  rw [rpow_add hy,mul_assoc]
  gcongr

end MillsMeasure.Prune
