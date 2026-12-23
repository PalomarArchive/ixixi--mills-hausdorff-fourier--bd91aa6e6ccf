module

public import MillsMeasure.TreeCodes

/-! For every exponent strictly below one, decoding a point back to its
parameter is Hölder continuous on the coded set. -/
@[expose] public noncomputable section
open Real Set MillsRigidity MillsRigidity.PrimeTree
namespace MillsMeasure.TreeCodes

variable {c : ℝ} (T : PrimeTree c) (p : T.labels) (hc : 1 < c)

private theorem exp_dominates {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A : ℝ, ∀ x ≥ A, a*x ≤ exp (b*x) := by
  let k := b / 2
  have hk : 0 < k := half_pos hb
  refine ⟨a / k^2,fun x hx => ?_⟩
  have hx₀ := (div_pos ha (pow_pos hk 2)).trans_le hx
  have h := (div_le_iff₀ (pow_pos hk 2)).mp hx
  calc
    a*x ≤ x*k^2*x := mul_le_mul_of_nonneg_right h hx₀.le
    _ = (k*x)^2 := by ring
    _ ≤ (exp (k*x))^2 := by
      have hl : k*x ≤ exp (k*x) := by linarith [add_one_le_exp (k*x)]
      gcongr
    _ = exp (b*x) := by
      rw [sq, ← exp_add, show k*x + k*x = b*x by unfold k; ring]

private theorem count_lower (v : UnitDigit) (n : ℕ) :
    exp ((c-1)*(c^n * coord T p hc v)) ≤
      exp c * T.B * (c^n * coord T p hc v) * count T (path T p v n).1 := by
  let q := (path T p v n).1
  let X := c^n * coord T p hc v
  obtain ⟨_,hl,hu⟩ := same_floor (T.prime _ q.property)
    (label_eq T p hc v n) (label_eq T p hc v n)
  change log q.val ≤ X at hl
  change X ≤ log q.val + 1 at hu
  have cp := zero_lt_one.trans hc
  have hb := T.pos
  calc
    exp ((c-1)*X) ≤ exp c * exp (c * log q.val - log q.val) := by
      rw [← exp_add, exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left hu cp.le]
    _ ≤ exp c * (T.B * log q.val * count T q) :=
      mul_le_mul_of_nonneg_left (count_scale T q) (exp_pos _).le
    _ = exp c * T.B * log q.val * count T q := by ring
    _ ≤ exp c * T.B * X * count T q := by gcongr

/-- Scale at level n associated with one path. -/
def scale (c σ : ℝ) (n : ℕ) (V : ℝ) : ℝ :=
  c^n * exp (σ * (c^n * V))

/-- After a uniformly bounded number of initial levels, branching absorbs
both the logarithmic loss and the factor c from rescaling. -/
private theorem scale_step {σ : ℝ} (hσ : σ < 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ v : UnitDigit,
      scale c σ (n+1) (coord T p hc v) ≤
        (count T (path T p v n).1:ℝ) * scale c σ n (coord T p hc v) := by
  have cp := zero_lt_one.trans hc
  have hb := T.pos
  obtain ⟨A,hA⟩ := exp_dominates (show 0 < c * exp c * T.B by positivity)
    (mul_pos (sub_pos.mpr hσ) (sub_pos.mpr hc))
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (A / log p.val) hc
  refine ⟨N,fun n hn v => ?_⟩
  let X := c^n * coord T p hc v
  let m : ℝ := count T (path T p v n).1
  have hv := coord_pos T p hc v
  have hX : A ≤ X := by
    have hlog := log_pos_label T p
    exact ((div_le_iff₀ hlog).mp hN.le).trans
      (mul_le_mul (pow_le_pow_right₀ hc.le hn) (coord_bounds T p hc v).1
        hlog.le (pow_pos cp _).le)
  have hXp : 0 < X := mul_pos (pow_pos cp _) hv
  have hm : c * exp (σ*(c-1)*X) ≤ m := by
    apply le_of_mul_le_mul_left _ (show 0 < exp c * T.B * X by positivity)
    calc
      exp c * T.B * X * (c * exp (σ*(c-1)*X)) =
          c * exp c * T.B * X * exp (σ*(c-1)*X) := by ring
      _ ≤ exp ((1-σ)*(c-1)*X) * exp (σ*(c-1)*X) :=
        mul_le_mul_of_nonneg_right (hA X hX) (exp_pos _).le
      _ = exp ((c-1)*X) := by rw [← exp_add]; ring_nf
      _ ≤ exp c * T.B * X * m := count_lower T p hc v n
  calc
    scale c σ (n+1) (coord T p hc v) =
        (c * exp (σ*(c-1)*X)) * scale c σ n (coord T p hc v) := by
      unfold scale X
      rw [pow_succ, mul_mul_mul_comm, ← exp_add]
      ring_nf
    _ ≤ m * scale c σ n (coord T p hc v) := by
      exact mul_le_mul_of_nonneg_right hm (by unfold scale; positivity)

private def growth (T : PrimeTree c) (p : T.labels) (hc : 1 < c)
    (σ C : ℝ) (v : UnitDigit) (n : ℕ) : ℝ :=
  max C (scale c σ n (coord T p hc v))

private def Controls (T : PrimeTree c) (p : T.labels) (hc : 1 < c) (σ C : ℝ) : Prop :=
  0 < C ∧ ∀ v : UnitDigit, growth T p hc σ C v 0 = C ∧
    ∀ n, growth T p hc σ C v (n+1) ≤
      count T (path T p v n).1 * growth T p hc σ C v n

private theorem controls_exists {σ : ℝ} (hs : 0 < σ) (hσ : σ < 1) :
    ∃ C : ℝ, Controls T p hc σ C := by
  obtain ⟨N,hN⟩ := scale_step T p hc hσ
  let C := scale c σ N (log p.val + 1)
  have cp := zero_lt_one.trans hc
  have hC : 0 < C := by unfold C scale; positivity
  refine ⟨C,hC,fun v => ?_⟩
  have hv := coord_pos T p hc v
  have hinit (n : ℕ) (hn : n ≤ N) : scale c σ n (coord T p hc v) ≤ C := by
    have hh := (coord_bounds T p hc v).2
    unfold C scale
    gcongr <;> exact hc.le
  refine ⟨max_eq_left (hinit 0 (Nat.zero_le _)),fun n => ?_⟩
  have hm : (1:ℝ) ≤ count T (path T p v n).1 := by
    linarith [count_real T (path T p v n).1]
  have hlow : C ≤ count T (path T p v n).1 * growth T p hc σ C v n :=
    (le_mul_of_one_le_left hC.le hm).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hm))
  refine max_le hlow ?_
  rcases le_or_gt N n with hn|hn
  · exact (hN n hn v).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hm))
  · exact (hinit _ hn).trans hlow

/-- Prefix growth before the two paths first choose distinct children. -/
private theorem common_bound {σ C : ℝ} (h : Controls T p hc σ C)
    (u v : UnitDigit) (n : ℕ)
    (hcommon : ∀ i ≤ n, (path T p u i).1 = (path T p v i).1) :
    growth T p hc σ C v n * |(u:ℝ) - v| ≤
      C * |((path T p u n).2:ℝ) - (path T p v n).2| := by
  induction n with
  | zero => rw [(h.2 v).1, path, path]
  | succ n ih =>
    have hparent := hcommon n (Nat.le_succ _)
    have hr := rest_same T hparent (hcommon (n+1) le_rfl)
    rw [hparent] at hr
    have hi := ih (fun i hi => hcommon i (Nat.le_succ_of_le hi))
    calc
      _ ≤ count T (path T p v n).1 *
          growth T p hc σ C v n * |(u:ℝ) - v| :=
        mul_le_mul_of_nonneg_right ((h.2 v).2 n) (abs_nonneg _)
      _ ≤ count T (path T p v n).1 *
          (C * |((path T p u n).2:ℝ) - (path T p v n).2|) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = _ := by rw [path, path, hr]; ring

private theorem first_split {σ C : ℝ} (h : Controls T p hc σ C) (hs : 0 < σ)
    {u v : UnitDigit} (hne : u ≠ v) :
    ∃ n : ℕ, (∀ i ≤ n, (path T p u i).1 = (path T p v i).1) ∧
      (path T p u (n+1)).1 ≠ (path T p v (n+1)).1 := by
  classical
  have hd := abs_pos.mpr (sub_ne_zero.mpr (show (u:ℝ) ≠ (v:ℝ) from fun e => hne (Subtype.ext e)))
  have hex : ∃ n, (path T p u n).1 ≠ (path T p v n).1 := by
    by_contra! ha
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C / |(u:ℝ) - v|) hc
    have hp := zero_lt_one.trans hc
    have hv := coord_pos T p hc v
    have ha₁ : c^n ≤ growth T p hc σ C v n :=
      (le_mul_of_one_le_right (pow_pos hp n).le
        (one_le_exp_iff.mpr (show 0 ≤ σ*(c^n * coord T p hc v) by positivity))).trans
          (le_max_right _ _)
    have ha₂ (a b : UnitDigit) : |(a:ℝ) - b| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [a.property.1,a.property.2,b.property.1,b.property.2]
    refine ((div_lt_iff₀ hd).mp hn).not_ge ?_
    exact (mul_le_mul_of_nonneg_right ha₁ hd.le).trans
      ((common_bound T p hc h u v n (fun i _ => ha i)).trans
        (mul_le_of_le_one_right h.1.le (ha₂ _ _)))
  have hh := Nat.find_spec hex
  have hmin (i : ℕ) := Nat.find_min (m := i) hex
  cases e : Nat.find hex with
  | zero => rw [e,path,path] at hh; exact (hh rfl).elim
  | succ n =>
    rw [e] at hh hmin
    exact ⟨n,fun i hi => not_not.mp (hmin i (Nat.lt_succ_of_le hi)),hh⟩

/-- Before splitting, both log coordinates lie in the same prime interval. -/
private theorem parent_bound (u v : UnitDigit) (n : ℕ)
    (he : (path T p u n).1 = (path T p v n).1) :
    exp (c^n * coord T p hc v) * |coord T p hc u - coord T p hc v| ≤ 2 := by
  have hu := label_eq T p hc u n
  rw [he] at hu
  have hh := (same_floor (T.prime _ (path T p v n).1.property)
    (label_eq T p hc v n) hu).1
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos (zero_lt_one.trans hc) n)] at hh
  exact (le_div_iff₀' (exp_pos _)).mp
    ((le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hc.le)).trans hh)

private theorem exp_upper (k U V : ℝ) (hk : 0 < k) :
    exp (k*V) - exp (k*U) ≤ k * exp (k*V) * |U - V| := by
  have h := exp_gap (k*V) (k*U)
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (U-V))
    (mul_pos hk (exp_pos (k*V))).le
  linarith only [h,hl]

/-- A block of consecutive ranks has a comparable span in integer labels,
including a block consisting of just two adjacent ranks. -/
private theorem split_bound {σ C : ℝ} (h : Controls T p hc σ C)
    (u v : UnitDigit) (n : ℕ)
    (hcommon : ∀ i ≤ n, (path T p u i).1 = (path T p v i).1)
    (hsplit : (path T p u (n+1)).1.val < (path T p v (n+1)).1.val) :
    scale c σ (n+1) (coord T p hc v) * |(u:ℝ) - v| ≤
      3*C * (c^(n+1) * exp (c^(n+1) * coord T p hc v) *
        |coord T p hc u - coord T p hc v|) := by
  let m : ℝ := count T (path T p v n).1
  have hh := common_bound T p hc h u v n hcommon
  have hr := rest_diff T hc (hcommon n le_rfl) hsplit
  rw [hcommon n le_rfl] at hr
  have hgap :
      m * |((path T p u n).2:ℝ) - (path T p v n).2| ≤
        3 * (exp (c^(n+1) * coord T p hc v) - exp (c^(n+1) * coord T p hc u)) := by
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hu := (Nat.floor_eq_iff (exp_pos _).le).mp (label_eq T p hc u (n+1))
    have hv := (Nat.floor_eq_iff (exp_pos _).le).mp (label_eq T p hc v (n+1))
    rw [path] at hu
    rw [path] at hv
    linarith only [hu.2,hv.1]
  have hC := h.1
  calc
    _ ≤ m * growth T p hc σ C v n * |(u:ℝ) - v| :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((h.2 v).2 n)) (abs_nonneg _)
    _ ≤ m * (C * |((path T p u n).2:ℝ) - (path T p v n).2|) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
    _ = C * (m * |((path T p u n).2:ℝ) - (path T p v n).2|) := by ring
    _ ≤ C * (3 * (exp (c^(n+1) * coord T p hc v) -
        exp (c^(n+1) * coord T p hc u))) := mul_le_mul_of_nonneg_left hgap hC.le
    _ ≤ _ := by
      rw [← mul_assoc, mul_comm C]
      exact mul_le_mul_of_nonneg_left
        (exp_upper _ _ _ (pow_pos (zero_lt_one.trans hc) _)) (by positivity)

private theorem interpolate {r d X : ℝ} (hr : 0 < r) (hr₁ : r < 1) (hd : 0 ≤ d)
    (hdX : exp X * d ≤ 2) :
    exp ((1-r)*X) * d ≤ (2:ℝ)^(1-r) * d^r := by
  have he : 0 ≤ 1-r := (sub_pos.mpr hr₁).le
  calc
    exp ((1-r)*X) * d = (exp X * d)^(1-r) * d^r := by
      rw [mul_rpow (exp_pos X).le hd, ← exp_mul, mul_assoc,
        ← rpow_add_of_nonneg hd he hr.le, sub_add_cancel, rpow_one, mul_comm X]
    _ ≤ (2:ℝ)^(1-r) * d^r :=
      mul_le_mul_of_nonneg_right
        (rpow_le_rpow (mul_nonneg (exp_pos X).le hd) hdX he) (rpow_nonneg hd _)

private theorem ordered_bound {r σ C : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (he : (1-σ)*c = 1-r) (h : Controls T p hc σ C)
    (u v : UnitDigit) (n : ℕ)
    (hcommon : ∀ i ≤ n, (path T p u i).1 = (path T p v i).1)
    (hsplit : (path T p u (n+1)).1.val < (path T p v (n+1)).1.val) :
    |(u:ℝ) - v| ≤ 3*C * (2:ℝ)^(1-r) * |coord T p hc u - coord T p hc v|^r := by
  let V := coord T p hc v
  let d := |coord T p hc u - coord T p hc v|
  let X := c^n * V
  let k := c^(n+1)
  have cp := zero_lt_one.trans hc
  have hC := h.1
  have hd : 0 ≤ d := abs_nonneg _
  have hX : exp X * d ≤ 2 := parent_bound T p hc u v n (hcommon n le_rfl)
  have hfactor : exp (k*V) = exp (σ*(k*V)) * exp ((1-r)*X) := by
    rw [← exp_add, ← he]
    unfold X k
    rw [pow_succ]
    ring_nf
  have hk : 0 < k := pow_pos cp _
  apply le_of_mul_le_mul_left _ (show 0 < scale c σ (n+1) V by unfold scale; positivity)
  calc
    _ ≤ 3*C * (k * exp (k*V) * d) := split_bound T p hc h u v n hcommon hsplit
    _ = k * exp (σ*(k*V)) * (3*C * (exp ((1-r)*X) * d)) := by rw [hfactor]; ring
    _ ≤ k * exp (σ*(k*V)) * (3*C * ((2:ℝ)^(1-r) * d^r)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (interpolate hr hr₁ hd hX) (by positivity)) (by positivity)
    _ = k * exp (σ*(k*V)) * (3*C * (2:ℝ)^(1-r) * d^r) := by ring

/-- Every exponent below one works on the same set of coded paths. -/
theorem inverse_bound {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ u v : UnitDigit,
      |(u:ℝ) - v| ≤ K * |point T p hc u - point T p hc v|^r := by
  have cp := zero_lt_one.trans hc
  let σ := 1 - (1-r)/c
  have hs : 0 < σ := sub_pos.mpr ((div_lt_iff₀ cp).mpr (by linarith))
  have hσ : σ < 1 := sub_lt_self _ (div_pos (sub_pos.mpr hr₁) cp)
  have he : (1-σ)*c = 1-r := by
    unfold σ
    rw [sub_sub_cancel, div_mul_cancel₀ _ cp.ne']
  obtain ⟨C,h⟩ := controls_exists T p hc hs hσ
  have hC := h.1
  refine ⟨3*C * (2:ℝ)^(1-r) * c^r, by positivity, fun u v => ?_⟩
  by_cases huv : u = v
  · subst v
    rw [sub_self,abs_zero]
    positivity
  obtain ⟨n,hcommon,hsplit⟩ := first_split T p hc h hs huv
  have horder : |(u:ℝ) - v| ≤ 3*C * (2:ℝ)^(1-r) *
      |coord T p hc u - coord T p hc v|^r := by
    rcases lt_or_gt_of_ne (show (path T p u (n+1)).1.val ≠ (path T p v (n+1)).1.val from
        fun e => hsplit (Subtype.ext e)) with hlt | hgt
    · exact ordered_bound T p hc hr hr₁ he h u v n hcommon hlt
    rw [abs_sub_comm (u:ℝ),abs_sub_comm (coord T p hc u)]
    exact ordered_bound T p hc hr hr₁ he h v u n (fun i hi => (hcommon i hi).symm) hgt
  have hg := rpow_le_rpow (abs_nonneg _) (coord_gap T p hc u v) hr.le
  rw [mul_rpow cp.le (abs_nonneg _)] at hg
  rw [mul_assoc (3*C * (2:ℝ)^(1-r))]
  exact horder.trans (mul_le_mul_of_nonneg_left hg (by positivity))

end MillsMeasure.TreeCodes
