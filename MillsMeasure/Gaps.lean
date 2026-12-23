module

public import MillsMeasure.Limits

/-! A gap between consecutive child cylinders absorbs two endpoint errors.
The argument also applies to intervals with more than two intersections. -/
@[expose] public noncomputable section
open Set Filter Real MeasureTheory
open scoped ENNReal Topology
namespace MillsMeasure

/-- Lower bound on every unit width in the cube band. -/
def step (m p : ℝ) := width m p / (3 * p^2 * (1 + err p)^4)

theorem step_pos {m p : ℝ} (hm : 0 < m) (hp : 0 < p) : 0 < step m p := by
  have := err_nonneg p
  exact div_pos (width_pos hm hp) (by positivity)

theorem step_small {m p : ℝ} (hm : 1 ≤ m) (hp : 1 < p) :
    step m p ≤ 1 / (3*p^3) := by
  have hp0 := one_pos.trans hp
  have hw := (width_log_bounds hm hp).1
  have hm0 := one_pos.trans_le hm
  have hw' : width m p ≤ 1/p := by
    rw [one_div, le_inv_comm₀ (width_pos hm0 hp0) hp0]
    exact (log_le_log_iff hp0 (inv_pos.mpr (width_pos hm0 hp0))).mp hw
  have he : 1 ≤ 1 + err p := le_add_of_nonneg_right (err_nonneg _)
  calc
    _ ≤ (1/p) / (3 * p^2 * 1^4) := by unfold step; gcongr
    _ = _ := by field_simp

theorem step_lower {m p q : ℝ} (hm : 1 ≤ m) (hp : 0 < p)
    (hs : p+1 ≤ p*(1+err p)) (hl : p^3 ≤ q) (hu : q+1 ≤ (p+1)^3) :
    step m p ≤ width (3*m) q := by
  have he := err_nonneg p
  have hw := (width_pos (show 0 < 3*m by linarith) ((pow_pos hp 3).trans_le hl)).le
  rw [step, div_le_iff₀ (by positivity), mul_comm (width (3*m) q)]
  refine (parent_child_width hm hp hl hu).2.trans (mul_le_mul_of_nonneg_right ?_ hw)
  calc
    _ ≤ 3 * (p*(1+err p))^4 / p^2 := by gcongr
    _ = _ := by field_simp

def hit (m : ℝ) (p : ℕ) (a b : ℝ) : Finset ℕ :=
  (children p).filter fun q => a ≤ edge (3*m) q ∧ edge (3*m) (q+1) ≤ b

theorem hit_child {m a b : ℝ} {p q : ℕ} (hq : q ∈ hit m p a b) : q ∈ children p :=
  (Finset.mem_filter.mp hq).1

theorem hit_mono {m a b b' : ℝ} {p : ℕ} (hb : b ≤ b') : hit m p a b ⊆ hit m p a b' :=
  fun _ hq => by
    obtain ⟨hc,ha,hu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hc,ha,hu.trans hb⟩

theorem edge_drop {m : ℝ} {p q r : ℕ} (hm : 1 ≤ m) (hp : 0 < (p:ℝ))
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hl : p^3 ≤ q) (hr : q ≤ r) (hu : r ≤ (p+1)^3) :
    ((r:ℝ)-q) * step m p ≤ edge (3*m) q - edge (3*m) r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have hw := step_lower (q := (r:ℝ)) hm hp hs (by exact_mod_cast hl.trans h)
      (by exact_mod_cast hu)
    unfold width at hw
    rw [Nat.cast_succ]
    linarith [ih (by omega)]

theorem hit_diameter {m a b : ℝ} {p q r : ℕ} (hm : 1 ≤ m) (hp : 0 < (p:ℝ))
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hab : a ≤ b)
    (hq : q ∈ hit m p a b) (hr : r ∈ hit m p a b) :
    (r:ℝ)-q ≤ (b-a) / step m p + 1 := by
  have hd := step_pos (one_pos.trans_le hm) hp
  obtain ⟨hq',-,hb⟩ := Finset.mem_filter.mp hq
  obtain ⟨hr',ha,-⟩ := Finset.mem_filter.mp hr
  rcases lt_or_ge q r with h | h
  · have ht := edge_drop hm hp hs (q := q+1)
      (by have := (mem_children.mp hq').2.1; omega) h (mem_children.mp hr').2.2.le
    rw [Nat.cast_add_one] at ht
    rw [← sub_le_iff_le_add, le_div_iff₀ hd]
    linarith
  · have h' : (r:ℝ) ≤ q := by exact_mod_cast h
    linarith [div_nonneg (sub_nonneg.mpr hab) hd.le]

theorem child_gap {m : ℝ} {p q r : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hq : q ∈ children p) (hr : r ∈ children p) (h : q < r) :
    edge (3*m) r + step m p ≤ edge (3*m) (q+1) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hd := step_pos (one_pos.trans_le hm) hp0
  have ht := edge_drop hm hp0 hs (q := q+1)
    (by have := (mem_children.mp hq).2.1; omega) h (mem_children.mp hr).2.2.le
  have hq2 := hp.trans_lt (child_gt hq)
  have ho := (mem_children.mp hq).1.odd_of_ne_two hq2.ne'
  have ho' := (mem_children.mp hr).1.odd_of_ne_two (hq2.trans h).ne'
  obtain ⟨u,hu⟩ := ho
  obtain ⟨v,hv⟩ := ho'
  have hl : (q:ℝ)+2 ≤ r := by exact_mod_cast (show q+2 ≤ r by omega)
  rw [Nat.cast_add_one] at ht
  linarith [mul_le_mul_of_nonneg_right (show 1 ≤ (r:ℝ)-(q+1) by linarith) hd.le]

/-- The intervals clipped to [a,b], and then lengthened on the right
by one step, are disjoint up to endpoints. -/
def clipped (m : ℝ) (q : ℕ) (a b : ℝ) :=
  min b (edge (3*m) q) - max a (edge (3*m) (q+1))

theorem clip_nonneg {m a b : ℝ} {p q : ℕ} (hm : 1 ≤ m) (hab : a ≤ b)
    (hq : q ∈ hit m p a b) : 0 ≤ clipped m q a b := by
  obtain ⟨hc,ha,hb⟩ := Finset.mem_filter.mp hq
  have hp : (0:ℝ) < q := by exact_mod_cast (mem_children.mp hc).1.pos
  exact sub_nonneg.mpr (max_le (le_min hab ha)
    (le_min hb (sub_pos.mp (width_pos (by linarith : 0 < 3*m) hp)).le))

theorem clip_sum {m a b : ℝ} {p : ℕ} (hm : 1 ≤ m) (hp : 2 ≤ p)
    (hs : (p:ℝ)+1 ≤ p*(1+err p)) (hab : a ≤ b) (S : Finset ℕ)
    (hS : S ⊆ hit m p a b) :
    (∑ q ∈ S, (clipped m q a b + step m p)) ≤ b - a + step m p := by
  let I (q : ℕ) := Ioc (max a (edge (3*m) (q+1))) (min b (edge (3*m) q) + step m p)
  have hd := step_pos (one_pos.trans_le hm) (show 0 < (p:ℝ) by exact_mod_cast (show 0 < p by omega))
  have hi (q) (hq : q ∈ S) (r) (hr : r ∈ S) (hqr : q < r) : Disjoint (I r) (I q) :=
    Ioc_disjoint_Ioc_of_le ((add_le_add_left (min_le_right _ _) _).trans
      ((child_gap hm hp hs (hit_child (hS hq)) (hit_child (hS hr)) hqr).trans (le_max_right _ _)))
  have hdis : (S : Set ℕ).PairwiseDisjoint I := by
    intro q hq r hr hqr
    rcases hqr.lt_or_gt with h | h
    · exact (hi q hq r hr h).symm
    · exact hi r hr q hq h
  have ht : (⋃ q ∈ S, I q) ⊆ Ioc a (b + step m p) := by
    exact iUnion₂_subset fun _ _ => Ioc_subset_Ioc (le_max_left _ _)
      (add_le_add_left (min_le_left _ _) _)
  have hu := measure_mono (μ := volume) ht
  rw [measure_biUnion_finset hdis (fun _ _ => measurableSet_Ioc), Real.volume_Ioc] at hu
  have hn (q) (hq : q ∈ S) := add_nonneg (clip_nonneg hm hab (hS hq)) hd.le
  apply (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ b-a+step m p)).mp
  rw [ENNReal.ofReal_sum_of_nonneg hn]
  simp only [I, Real.volume_Ioc, ← sub_add_eq_add_sub] at hu
  exact hu

end MillsMeasure
