module

public import MillsMeasure.Prune
public import MillsMeasure.PrimeBranching
public import Sidon.NumberTheory.SmoothedPrimeDetection

/-! A local bound for the smoothed von Mangoldt sum. In the short
intervals needed for pruning, each exponent above one contributes
at most one prime power. -/
@[expose] public noncomputable section
open Real Filter Finset MillsRigidity Sidon
open scoped Topology
namespace MillsMeasure.Prune

private theorem power_spacing {a b k : ℕ} (ha : 1 ≤ a) (hab : a < b) (hk : 2 ≤ k)
    {H : ℝ} (hH : H^2 ≤ (a:ℝ)^k) : (a:ℝ)^k + H ≤ (b:ℝ)^k := by
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  have hsq : H^2 ≤ ((a:ℝ)^(k-1))^2 := by
    rw [← pow_mul]
    exact hH.trans (pow_le_pow_right₀ ha' (by omega))
  have hle : H ≤ (a:ℝ)^(k-1) := le_of_sq_le_sq hsq (by positivity)
  calc
    _ ≤ (a:ℝ)^k + (a:ℝ)^(k-1) := by gcongr
    _ = (a:ℝ)^(k-1) * ((a:ℝ)+1) := by
      rw [mul_add, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
    _ ≤ (b:ℝ)^(k-1) * (b:ℝ) := by
      have h1 : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
      gcongr
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]

private theorem higher_power_count {P H L : ℝ} (hh : 0 < H) (hsq : H^2 ≤ P) (hl : 0 ≤ L)
    (D : Finset ℕ)
    (hd : ∀ x ∈ D, IsPrimePow x ∧ ¬ x.Prime ∧ P ≤ x ∧ (x:ℝ) ≤ P+H/2 ∧ log x ≤ L) :
    (D.card:ℝ) ≤ L / log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have repr : ∀ x ∈ D, ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a^k = x := by
    intro x hx
    obtain ⟨a,k,ha,hk,he⟩ := (isPrimePow_nat_iff x).mp (hd x hx).1
    refine ⟨a,k,ha.two_le,?_,he⟩
    by_contra! h
    rw [show k = 1 by omega,pow_one] at he
    exact (hd x hx).2.1 (he ▸ ha)
  choose! a k ha hk he using repr
  have bound (x : ℕ) (hx : x ∈ D) :
      P ≤ (a x : ℝ)^(k x) ∧ (a x : ℝ)^(k x) ≤ P + H/2 ∧ log ((a x : ℝ)^(k x)) ≤ L := by
    rw [← Nat.cast_pow,he x hx]
    exact (hd x hx).2.2
  have sep (x : ℕ) (hx : x ∈ D) (y : ℕ) (hy : y ∈ D) (heq : k x = k y) :
      a x ≤ a y := by
    by_contra! hlt
    have hs := power_spacing (le_trans (by decide) (ha y hy)) hlt (hk y hy)
      (hsq.trans (bound y hy).1)
    rw [← heq] at hs
    have h1 := (bound y hy).1
    rw [← heq] at h1
    linarith only [hs,h1,(bound x hx).2.1,hh]
  have hcard : D.card ≤ (Finset.Icc 1 ⌊L / log 2⌋₊).card := by
    apply Finset.card_le_card_of_injOn k
    · intro x hx
      have h1 := (bound x hx).2.2
      rw [log_pow] at h1
      have h2 : (2:ℝ) ≤ a x := by exact_mod_cast ha x hx
      exact mem_Icc.mpr ⟨le_trans (by decide) (hk x hx), Nat.le_floor
        ((le_div_iff₀ hlog).mpr ((mul_le_mul_of_nonneg_left
          (log_le_log (by norm_num) h2) (Nat.cast_nonneg _)).trans h1))⟩
    intro x hx y hy heq
    have heq' := le_antisymm (sep x hx y hy heq) (sep y hy x hx heq.symm)
    exact (he x hx).symm.trans (by rw [heq',heq,he y hy])
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (div_nonneg hl hlog.le))

private theorem local_detector_bound {P H L h t : ℝ} (n : ℕ)
    (hh : 0 < H) (hsq : H^2 ≤ P) (hl : 0 ≤ L) (hL : log (P+H/2) ≤ L)
    (hstep : 0 < h) (ht : P ≤ exp t) (ht' : exp (t + (↑(n+2:ℕ):ℝ)*h) ≤ P + H/2) :
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ P ≤ q ∧ (q:ℝ) ≤ P+H/2) ∧
      (fwdDiff h)^[n+2] (smoothedMangoldt n) t ≤
        ((S.card:ℝ) + L / log 2) * (L * h^(n+1)) := by
  classical
  let I := Finset.Icc 1 ⌊exp (t + (↑(n+2:ℕ):ℝ)*h)⌋₊
  let A := I.filter fun (x : ℕ) => IsPrimePow x ∧ t ≤ log x
  have ha (x : ℕ) (hx : x ∈ A) : IsPrimePow x ∧ P ≤ x ∧ (x:ℝ) ≤ P+H/2 ∧ log x ≤ L := by
    obtain ⟨hi,hprime,htx⟩ := mem_filter.mp hx
    have hx0 : 0 < (x:ℝ) := by exact_mod_cast (mem_Icc.mp hi).1
    have hx' := ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp hi).2).trans ht'
    exact ⟨hprime,ht.trans ((le_log_iff_exp_le hx0).mp htx),hx',
      (log_le_log hx0 hx').trans hL⟩
  let S := A.filter Nat.Prime
  let D := A.filter fun x => ¬ x.Prime
  have hD : (D.card:ℝ) ≤ L / log 2 := by
    apply higher_power_count hh hsq hl
    intro x hx
    obtain ⟨hA,hn⟩ := mem_filter.mp hx
    exact ⟨(ha x hA).1,hn,(ha x hA).2⟩
  refine ⟨S,?_,?_⟩
  · intro q hq
    obtain ⟨hA,hpr⟩ := mem_filter.mp hq
    exact ⟨hpr,(ha q hA).2.1,(ha q hA).2.2.1⟩
  let f (x : ℕ) := ArithmeticFunction.vonMangoldt x * primeDetectorKernel (n+2) h (t-log x)
  rw [fwdDiff_iter_smoothedMangoldt n hstep.le t]
  change ∑ x ∈ I, f x ≤ _
  have he : (S.card:ℝ) + (D.card:ℝ) = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) Nat.Prime
  calc
    _ = ∑ x ∈ A, f x := by
      symm
      apply sum_subset (filter_subset _ _)
      intro x hx hn
      by_cases hprime : IsPrimePow x
      · have hx' : log x < t := lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hx,hprime,h⟩)
        dsimp only [f]
        rw [primeDetectorKernel_eq_zero (by omega) hstep.le (Or.inr (sub_pos.mpr hx')),mul_zero]
      dsimp only [f]
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hprime,zero_mul]
    _ ≤ ∑ _x ∈ A, L * h^(n+1) := by
      apply sum_le_sum
      intro x hx
      have hk := primeDetectorKernel_bounds (by omega : 0 < n+2) hstep.le (t-log x)
      exact mul_le_mul (ArithmeticFunction.vonMangoldt_le_log.trans (ha x hx).2.2.2)
        hk.2 hk.1 hl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← he]
      exact mul_le_mul_of_nonneg_right (add_le_add_right hD _) (by positivity)

private theorem support_upper {Y p c t : ℝ} (hy : 2 ≤ Y) (hp : Y ≤ p)
    (hp' : p < 2*Y) (ht : t ≤ log (p^c) + 1/(64*Y)) :
    let h := 1 / (20 * Y)
    exp (t + (↑(1+2:ℕ):ℝ)*h) ≤ p^c + p^(c-1)/2 := by
  intro h
  have hY : 0 < Y := by linarith
  have hp0 := hY.trans_le hp
  have h1 : 1/(5*Y) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have h2 : 1/(64*Y) + (↑(1+2:ℕ):ℝ)*h ≤ 1/(5*Y) := by
    unfold h
    push_cast
    field_simp
    norm_num
  have h3 : exp (1/(5*Y)) ≤ 1 + 1/(2*p) := by
    refine (exp_bound_div_one_sub_of_interval (by positivity) h1).trans ?_
    rw [div_le_iff₀ (by linarith)]
    field_simp
    linarith
  calc
    _ ≤ exp (log (p^c) + 1/(5*Y)) := exp_le_exp.mpr (by linarith only [ht,h2])
    _ ≤ p^c * (1 + 1/(2*p)) := by
      rw [exp_add,exp_log (rpow_pos_of_pos hp0 _)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [rpow_sub_one hp0.ne']; field_simp

/-- Over a parent with too few prime children the smoothed sum is small
throughout a fixed fraction of the logarithmic window. -/
theorem poor_kernel {c : ℝ} (hc : 1 < c) (ht : c ≤ 2) :
    ∀ᶠ Y : ℝ in atTop, ∀ p : ℕ, Y ≤ p → (p:ℝ) < 2*Y →
      ¬Good c 60 p → ∀ t : ℝ, log ((p:ℝ)^c) ≤ t → t ≤ log ((p:ℝ)^c) + 1/(64*Y) →
      let h := 1 / (20 * Y)
      (fwdDiff h)^[1+2] (smoothedMangoldt 1) t ≤ exp t * h^(1+2) / 4 := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hlog : Tendsto (fun x : ℝ => log x ^ 2 / x^(c-1)) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hc)).tendsto_div_nhds_zero
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (hlog.eventually (gt_mem_nhds (show 0 < log 2 / 1440 by positivity)))
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop R,
    (tendsto_rpow_atTop (sub_pos.mpr hc)).eventually (eventually_gt_atTop 2)]
    with Y hY hy hlarge p hp hp' hg t ht₁ ht₂ h
  have hY0 : 0 < Y := by linarith
  have hp1 : 1 < (p:ℝ) := by linarith
  have hp0 := one_pos.trans hp1
  have hstep : 0 < h := by unfold h; positivity
  let P := (p:ℝ)^c
  let H := (p:ℝ)^(c-1)
  have hH : 2 < H := hlarge.trans_le (rpow_le_rpow hY0.le hp (sub_pos.mpr hc).le)
  have hH0 : 0 < H := by linarith
  have hP : 0 < P := rpow_pos_of_pos hp0 c
  have hl := log_pos hp1
  have hL : P+H/2 ≤ 2*P := by
    have hle : H ≤ P := rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    linarith
  have hlogP : log (P+H/2) ≤ 3*log p := by
    have h1 := log_le_log (by positivity) (hL.trans
      (mul_le_mul_of_nonneg_right (hY.trans hp) hP.le))
    unfold P at h1
    rw [log_mul hp0.ne' (rpow_pos_of_pos hp0 _).ne',log_rpow hp0] at h1
    nlinarith
  have hsq : H^2 ≤ P := by
    unfold H P
    rw [← rpow_mul_natCast hp0.le]
    exact rpow_le_rpow_of_exponent_le hp1.le (by push_cast; linarith)
  have htp : P ≤ exp t := (log_le_iff_le_exp hP).mp ht₁
  obtain ⟨S,hs,hsum⟩ := local_detector_bound 1 hH0 hsq (by positivity) hlogP hstep htp
    (support_upper hY hp hp' ht₂)
  have hpr : (S.card:ℝ) * (3*log p) ≤ H / 160 := by
    rw [le_div_iff₀ (by positivity)]
    by_contra! hbad
    apply hg
    refine ⟨S, by change H ≤ _; linarith only [hbad],?_⟩
    intro q hq
    obtain ⟨hprime,hlo,hhi⟩ := hs q hq
    refine ⟨hprime,hlo,hhi.trans hL,?_⟩
    have hr : P + c*H ≤ (p+1:ℝ)^c := room_for_children hp0 hc.le
    nlinarith only [hH,hhi,hr,mul_pos (sub_pos.mpr hc) hH0]
  have hpp : (3*log p / log 2) * (3*log p) ≤ H / 160 := by
    have h1 : log p ^ 2 / H < log 2 / 1440 := hR p (hy.trans hp)
    field_simp at h1 ⊢
    linarith only [h1]
  have hscale : H / 20 ≤ exp t * h := by
    change H / 20 ≤ exp t * (1 / (20 * Y))
    unfold H
    rw [rpow_sub_one hp0.ne']
    change P / p / 20 ≤ _
    field_simp
    simpa only [mul_comm (exp t)] using mul_le_mul htp hp hY0.le (exp_pos _).le
  refine hsum.trans ?_
  calc
    _ = ((S.card:ℝ) * (3*log p) + (3*log p / log 2) * (3*log p)) * h^(1+1) := by ring
    _ ≤ (exp t * h / 4) * h^(1+1) :=
      mul_le_mul_of_nonneg_right (by
        linarith only [hpr,hpp,hscale]) (by positivity)
    _ = exp t * h^(1+2) / 4 := by ring

end MillsMeasure.Prune
