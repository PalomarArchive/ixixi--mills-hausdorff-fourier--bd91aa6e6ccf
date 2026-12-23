module

public import MillsRigidity.PrimeTree
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.GCongr

/-! Parametrizing paths from a prescribed initial prime by the unit interval. -/
@[expose] public noncomputable section
open Real Set MillsRigidity MillsRigidity.PrimeTree
namespace MillsMeasure

/-- Fix the first label. Our prime tests start at level one. -/
def firstPrimeSection (c : ℝ) (p : ℕ) : Set ℝ :=
  {x ∈ MillsRigidity.W c | ⌊x ^ c⌋₊ = p}

namespace TreeCodes
variable {c : ℝ} (T : PrimeTree c)

abbrev UnitDigit := ↥(Ico (0:ℝ) 1)

def pool (p : T.labels) : Finset ℕ := (T.children p p.property).choose

def count (p : T.labels) : ℕ := (pool T p).card

theorem count_two (p : T.labels) : 2 ≤ count T p :=
  (T.children p p.property).choose_spec.1

theorem count_real (p : T.labels) : 2 ≤ (count T p : ℝ) := by
  exact_mod_cast count_two T p

theorem count_scale (p : T.labels) :
    exp (c*log (p:ℕ) - log (p:ℕ)) ≤ T.B*log (p:ℕ)*count T p :=
  (T.children p p.property).choose_spec.2.1

def rank (p : T.labels) (u : UnitDigit) : Fin (count T p) :=
  ⟨⌊(count T p:ℝ)*(u:ℝ)⌋₊, by
    have hc : (0:ℝ) < count T p := by linarith [count_real T p]
    exact (Nat.floor_lt (mul_nonneg hc.le u.property.1)).mpr
      (mul_lt_of_lt_one_right hc u.property.2)⟩

def rest (p : T.labels) (u : UnitDigit) : UnitDigit :=
  ⟨(count T p:ℝ)*(u:ℝ) - (rank T p u).val, by
    refine ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (by positivity) u.property.1)),?_⟩
    exact sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

def child (p : T.labels) (u : UnitDigit) : T.labels :=
  let i := rank T p u
  ⟨(pool T p).orderEmbOfFin rfl i,
   ((T.children p p.property).choose_spec.2.2 _ ((pool T p).orderEmbOfFin_mem rfl i)).1⟩

theorem child_edge (p : T.labels) (u : UnitDigit) :
    Edge c (p:ℕ) (child T p u) :=
  ((T.children p p.property).choose_spec.2.2 _
    ((pool T p).orderEmbOfFin_mem rfl (rank T p u))).2

theorem child_gt_two (hc : 1 < c) (p : T.labels) (u : UnitDigit) :
    2 < (child T p u).val := by
  have hp := T.prime _ p.property
  have h : 1 < ((p:ℕ):ℝ) := by exact_mod_cast hp.one_lt
  have h₁ := (mul_lt_mul_of_pos_right hc (log_pos h))
  rw [one_mul] at h₁
  have h₂ := h₁.trans_le (child_edge T p u).1
  have h₃ : (p.val:ℝ) < ((child T p u).val:ℝ) := lt_of_not_ge fun h' =>
    h₂.not_ge (log_le_log (by exact_mod_cast (T.prime _ (child T p u).property).pos)
      (show ((child T p u).val:ℝ) ≤ (p.val:ℝ) from h'))
  have h₄ : (p:ℕ) < (child T p u).val := by exact_mod_cast h₃
  exact hp.two_le.trans_lt h₄

abbrev Node := T.labels × UnitDigit

def step (x : Node T) : Node T := (child T x.1 x.2, rest T x.1 x.2)

theorem step_edge (x : Node T) : Edge c (x.1:ℕ) ((step T x).1:ℕ) :=
  child_edge T _ _

theorem rest_same {x y : Node T} (hp : x.1 = y.1)
    (hq : (step T x).1 = (step T y).1) :
    |((step T x).2:ℝ) - ((step T y).2:ℝ)| =
      count T x.1 * |(x.2:ℝ) - (y.2:ℝ)| := by
  obtain ⟨p,u⟩ := x
  obtain ⟨q,v⟩ := y
  change p = q at hp
  subst q
  have he : (child T p u).val = (child T p v).val := congrArg (fun a : T.labels => a.val) hq
  have h : rank T p u = rank T p v :=
    ((pool T p).orderEmbOfFin rfl).injective he
  change |(count T p:ℝ)*(u:ℝ) - (rank T p u).val -
    ((count T p:ℝ)*(v:ℝ) - (rank T p v).val)| = count T p * |(u:ℝ) - v|
  rw [h, sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem emb_gap {m : ℕ} (f : Fin m ↪o ℕ) (i j : Fin m) (h : i ≤ j) :
    f i + j.val ≤ f j + i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction j using Fin.induction with
    | zero =>
      have eq : i = 0 := le_antisymm h (Fin.zero_le _)
      subst i
      exact le_rfl
    | succ j ih =>
      rcases eq_or_lt_of_le h with e|e
      · subst i; exact le_rfl
      have hi := ih (Fin.le_castSucc_iff.mpr e)
      have hlt : f j.castSucc < f j.succ := f.strictMono Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc,Fin.val_succ] at hi ⊢
      omega

theorem rest_diff (hc : 1 < c) {x y : Node T} (hp : x.1 = y.1)
    (hq : (step T x).1.val < (step T y).1.val) :
    count T x.1 * |(x.2:ℝ) - (y.2:ℝ)| ≤
      3 * (((step T y).1.val:ℝ) - ((step T x).1.val:ℝ) - 1) := by
  obtain ⟨p,u⟩ := x
  obtain ⟨q,v⟩ := y
  change p = q at hp
  subst q
  let a := (child T p u).val
  let b := (child T p v).val
  change a < b at hq
  have odd (w : UnitDigit) := (T.prime _ (child T p w).property).odd_of_ne_two
    (child_gt_two T hc p w).ne'
  have hab : a + 2 ≤ b := by
    obtain ⟨i,hi⟩ := odd u
    obtain ⟨j,hj⟩ := odd v
    unfold a b at *
    omega
  let f : Fin (count T p) ↪o ℕ := (pool T p).orderEmbOfFin rfl
  have hlt : rank T p u < rank T p v := f.lt_iff_lt.mp hq
  have hdiff : (a:ℝ) + (rank T p v).val ≤ (b:ℝ) + (rank T p u).val := by
    exact_mod_cast emb_gap f _ _ hlt.le
  have hgap : (a:ℝ) + 2 ≤ b := by exact_mod_cast hab
  have hr (z : UnitDigit) : ((rank T p z).val:ℝ) ≤ count T p * (z:ℝ) ∧
      (count T p:ℝ) * z < ((rank T p z).val:ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by positivity) z.property.1), Nat.lt_floor_add_one _⟩
  have hi : ((rank T p u).val:ℝ) ≤ (rank T p v).val :=
    Nat.cast_le.mpr hlt.le
  change (count T p:ℝ) * |(u:ℝ) - v| ≤ 3 * ((b:ℝ) - a - 1)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (count T p)), ← abs_mul, mul_sub]
  apply abs_le.mpr
  constructor <;> linarith [(hr u).1,(hr u).2,(hr v).1,(hr v).2]

def path (p : T.labels) (u : UnitDigit) : ℕ → Node T
  | 0 => (p,u)
  | n+1 => step T (path p u n)

variable (p : T.labels)

theorem path_log (hc : 1 < c) (u : UnitDigit) :
    ∃ x : ℝ, ∀ n : ℕ, ⌊exp (c^n*x)⌋₊ = (path T p u n).1.val := by
  let a := fun i => (path T p u i).1
  let l := fun i => lo c i (a i).val
  let b := fun i => hi c i (a i).val
  have ne (i : ℕ) : l i ≤ l (i+1) ∧ b (i+1) < b i :=
    nest (n := i) hc (step_edge T (path T p u i))
  have hl : Monotone l := monotone_nat_of_le_succ fun i => (ne i).1
  have hb : StrictAnti b := strictAnti_nat_of_succ_lt fun i => (ne i).2
  have hlb (i : ℕ) : l i ≤ b i := by
    have hp := (T.prime _ (a i).property).pos
    have cp := zero_lt_one.trans hc
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp)
      (by linarith)) (pow_pos cp _).le
  obtain ⟨x,hlo,hhi⟩ := exists_between_of_forall_le (range_nonempty l) (range_nonempty b)
    (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact (hl (le_max_left i j)).trans
        ((hlb _).trans (hb.antitone (le_max_right i j))))
  refine ⟨x,fun n => interval_label hc (T.prime _ (a n).property) ?_⟩
  exact ⟨hlo (mem_range_self n),
    lt_of_le_of_lt (hhi (mem_range_self (n+1))) (hb (Nat.lt_succ_self n))⟩

variable (hc : 1 < c)

def coord (hc : 1 < c) (u : UnitDigit) : ℝ := (path_log T p hc u).choose

theorem label_eq (u : UnitDigit) (n : ℕ) :
    ⌊exp (c^n*coord T p hc u)⌋₊ = (path T p u n).1.val :=
  (path_log T p hc u).choose_spec n

theorem coord_bounds (u : UnitDigit) :
    log p.val ≤ coord T p hc u ∧ coord T p hc u ≤ log p.val + 1 := by
  have h : ⌊exp (coord T p hc u)⌋₊ = p.val := by
    simpa only [pow_zero, one_mul, path] using label_eq T p hc u 0
  exact (same_floor (T.prime _ p.property) h h).2

theorem log_pos_label : 0 < log p.val :=
  log_pos (by exact_mod_cast (T.prime _ p.property).one_lt)

theorem coord_pos (u : UnitDigit) : 0 < coord T p hc u :=
  (log_pos_label T p).trans_le (coord_bounds T p hc u).1

def point (hc : 1 < c) (u : UnitDigit) : ℝ := exp (coord T p hc u / c)

theorem point_mem (u : UnitDigit) :
    point T p hc u ∈ firstPrimeSection c p.val := by
  have cp := zero_lt_one.trans hc
  have h (n : ℕ) :
      ⌊exp (c^(n+1)*(coord T p hc u / c))⌋₊ = (path T p u n).1.val := by
    rw [pow_succ, mul_assoc, mul_div_cancel₀ _ cp.ne', label_eq]
  refine ⟨exp_mem_W.mpr ⟨div_pos (coord_pos T p hc u) cp,?_⟩,?_⟩
  · intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [h n]
      exact T.prime _ (path T p u n).1.property
  · unfold point
    rw [← Real.exp_mul,div_mul_cancel₀ _ cp.ne']
    simpa only [pow_zero, one_mul,path] using label_eq T p hc u 0

theorem coord_gap (u v : UnitDigit) :
    |coord T p hc u - coord T p hc v| ≤ c * |point T p hc u - point T p hc v| := by
  have cp := zero_lt_one.trans hc
  have aux (x y : UnitDigit) : coord T p hc x - coord T p hc y ≤
      c * |point T p hc x - point T p hc y| := by
    rw [← div_le_iff₀' cp, sub_div]
    by_cases he : coord T p hc x / c ≤ coord T p hc y / c
    · exact (sub_nonpos.mpr he).trans (abs_nonneg _)
    have h1 := one_le_exp_iff.mpr (div_pos (coord_pos T p hc y) cp).le
    exact le_trans (le_mul_of_one_le_left (sub_nonneg.mpr (le_of_not_ge he)) h1)
      ((exp_gap _ _).trans (le_abs_self _))
  apply abs_sub_le_iff.mpr
  exact ⟨aux u v, by rw [abs_sub_comm]; exact aux v u⟩

end TreeCodes
end MillsMeasure
