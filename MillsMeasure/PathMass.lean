module

public import MillsMeasure.Branching

/-! Descendant sums and exact conservation. The upper and lower envelopes
are super- and subadditive on the tree, with a gap tending to zero. -/
@[expose] public noncomputable section
open Real Filter Finset
open scoped Topology
namespace MillsMeasure

abbrev TreeWeight := ℝ → ℕ → ℝ

def descendants (f : TreeWeight) : ℕ → TreeWeight
  | 0 => f
  | n+1 => fun m p => ∑ q ∈ children p, descendants f n (3*m) q

def upper : TreeWeight := fun m p => exp (9 * err p) * weight m p
def lower : TreeWeight := fun m p => exp (-(9 * err p)) * weight m p
def raw : TreeWeight := fun m p => weight m p

def tailMass (m : ℝ) (p : ℕ) : ℝ := ⨅ n, descendants upper n m p

/-- A threshold shared by all starting exponents and all subtrees. -/
structure Regular (N : ℕ) : Prop where
  two : 2 ≤ N
  bounds : ∀ p : ℕ, N ≤ p → ∀ m : ℝ, 1 ≤ m →
    weight m p ≤ exp (8 * err p) * ∑ q ∈ children p, weight (3*m) q ∧
    (∑ q ∈ children p, weight (3*m) q) ≤ exp (8 * err p) * weight m p

theorem regular_exists (h : SchoenfeldInput) : ∃ N, Regular N := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (sum_child_weight h)
  exact ⟨max N 2, le_max_right _ _, fun p hp => hN p (le_trans (le_max_left _ _) hp)⟩

namespace Regular
variable {N p q : ℕ} (h : Regular N) {m : ℝ}
include h

theorem large (hp : N ≤ p) : 1 < (p:ℝ) := by
  exact_mod_cast (show 1 < p from h.two.trans hp)

omit h in
theorem next (hp : N ≤ p) (hq : q ∈ children p) : N ≤ q :=
  hp.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) p).trans (mem_children.mp hq).2.1.le)

theorem contracts (hp : N ≤ p) (hq : q ∈ children p) :
    9 * err q ≤ err p := by
  have hc := err_child (h.large hp) (q := q) (by exact_mod_cast (mem_children.mp hq).2.1.le)
  linarith

theorem sandwich (hm : 1 ≤ m) (hp : N ≤ p) :
    0 < lower m p ∧ lower m p ≤ raw m p ∧ raw m p ≤ upper m p := by
  have hw := weight_pos (one_pos.trans_le hm) (h.large hp)
  have he := err_nonneg p
  refine ⟨mul_pos (exp_pos _) hw, mul_le_of_le_one_left hw.le
    (exp_le_one_iff.mpr (by linarith)), le_mul_of_one_le_left hw.le
    (one_le_exp_iff.mpr (by linarith))⟩

theorem envelopes (hm : 1 ≤ m) (hp : N ≤ p) :
    lower m p ≤ ∑ q ∈ children p, lower (3*m) q ∧
    (∑ q ∈ children p, upper (3*m) q) ≤ upper m p := by
  have hw (q) (hq : q ∈ children p) :=
    (weight_pos (show 0 < 3*m by linarith) (h.large (next hp hq))).le
  obtain ⟨hl,hu⟩ := h.bounds p hp m hm
  constructor
  · calc
      _ ≤ exp (-(9 * err p)) * (exp (8 * err p) * ∑ q ∈ children p, weight (3*m) q) :=
        mul_le_mul_of_nonneg_left hl (exp_pos _).le
      _ = ∑ q ∈ children p, exp (-err p) * weight (3*m) q := by
        rw [← mul_assoc, ← exp_add, show -(9 * err p) + 8 * err p = -err p by ring, mul_sum]
      _ ≤ _ := sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
        (exp_le_exp.mpr (neg_le_neg (h.contracts hp hq))) (hw q hq)
  · calc
      _ ≤ ∑ q ∈ children p, exp (err p) * weight (3*m) q :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right
          (exp_le_exp.mpr (h.contracts hp hq)) (hw q hq)
      _ ≤ exp (err p) * (exp (8 * err p) * weight m p) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hu (exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← exp_add, show err p + 8 * err p = 9 * err p by ring]; rfl

theorem truncated (hm : 1 ≤ m) (hp : N ≤ p) (n : ℕ) :
    lower m p ≤ descendants lower n m p ∧
    descendants lower n m p ≤ descendants raw n m p ∧
    descendants raw n m p ≤ descendants upper n m p ∧
    descendants upper (n+1) m p ≤ descendants upper n m p := by
  induction n generalizing p m with
  | zero => exact ⟨le_rfl, (h.sandwich hm hp).2.1, (h.sandwich hm hp).2.2, (h.envelopes hm hp).2⟩
  | succ n ih =>
    have hi (q) (hq : q ∈ children p) := ih (show 1 ≤ 3*m by linarith) (next hp hq)
    exact ⟨(h.envelopes hm hp).1.trans (sum_le_sum fun q hq => (hi q hq).1),
      sum_le_sum fun q hq => (hi q hq).2.1, sum_le_sum fun q hq => (hi q hq).2.2.1,
      sum_le_sum fun q hq => (hi q hq).2.2.2⟩

theorem mass_bounds (hm : 1 ≤ m) (hp : N ≤ p) :
    lower m p ≤ tailMass m p ∧ tailMass m p ≤ upper m p := by
  have hb (n : ℕ) : lower m p ≤ descendants upper n m p := by
    obtain ⟨ha,hb,hc,-⟩ := h.truncated hm hp n
    exact ha.trans (hb.trans hc)
  exact ⟨le_ciInf hb, ciInf_le (show BddBelow (Set.range fun n => descendants upper n m p)
    from ⟨lower m p, Set.forall_mem_range.mpr hb⟩) 0⟩

theorem mass_pos (hm : 1 ≤ m) (hp : N ≤ p) : 0 < tailMass m p :=
  (h.sandwich hm hp).1.trans_le (h.mass_bounds hm hp).1

theorem upper_tendsto (hm : 1 ≤ m) (hp : N ≤ p) :
    Tendsto (fun n => descendants upper n m p) atTop (𝓝 (tailMass m p)) := by
  apply tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (h.truncated hm hp n).2.2.2)
  refine ⟨lower m p, Set.forall_mem_range.mpr fun n => ?_⟩
  obtain ⟨ha,hb,hc,-⟩ := h.truncated hm hp n
  exact ha.trans (hb.trans hc)

theorem conserve (hm : 1 ≤ m) (hp : N ≤ p) :
    tailMass m p = ∑ q ∈ children p, tailMass (3*m) q := by
  apply tendsto_nhds_unique ((h.upper_tendsto hm hp).comp (tendsto_add_atTop_nat 1))
  exact tendsto_finsetSum _ fun q hq => h.upper_tendsto (by linarith) (next hp hq)

theorem envelope_gap (hm : 1 ≤ m) (hp : N ≤ p) (n : ℕ) :
    descendants upper n m p ≤
      exp (9 * err p * (1/9)^n) * descendants raw n m p := by
  induction n generalizing m p with
  | zero => simp [descendants, upper, raw]
  | succ n ih =>
    simp only [descendants, mul_sum]
    apply sum_le_sum
    intro q hq
    have hm' : 1 ≤ 3*m := by linarith
    have hp' := next hp hq
    obtain ⟨ha,hb,-⟩ := h.truncated hm' hp' n
    have hw := (h.sandwich hm' hp').1.le.trans (ha.trans hb)
    refine (ih hm' hp').trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hw)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h.contracts hp hq]) (by positivity)

theorem raw_tendsto (hm : 1 ≤ m) (hp : N ≤ p) :
    Tendsto (fun n => descendants raw n m p) atTop (𝓝 (tailMass m p)) := by
  have ht := h.upper_tendsto hm hp
  have he : Tendsto (fun n : ℕ => exp (9 * err p * (1/9)^n)) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/9) (by norm_num)).const_mul (9 * err p)).rexp
  have ht' := ht.div he one_ne_zero
  rw [div_one] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht' ht (fun n => ?_)
    (fun n => (h.truncated hm hp n).2.2.1)
  exact (div_le_iff₀ (exp_pos _)).mpr ((h.envelope_gap hm hp n).trans_eq (mul_comm _ _))

end Regular

/-- The limit also covers the finitely many levels below the threshold. -/
def pathMass (m : ℝ) (p : ℕ) : ℝ := limUnder atTop (fun n => descendants raw n m p)

theorem child_gt {p q : ℕ} (hq : q ∈ children p) : p < q :=
  (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans_lt (mem_children.mp hq).2.1

namespace Regular
variable {N p : ℕ} (h : Regular N) {m : ℝ}
include h

theorem pathMass_eq (hm : 1 ≤ m) (hp : N ≤ p) :
    pathMass m p = tailMass m p := (h.raw_tendsto hm hp).limUnder_eq

theorem pathMass_tendsto (hm : 1 ≤ m) (hp : 2 ≤ p) :
    Tendsto (fun n => descendants raw n m p) atTop (𝓝 (pathMass m p)) := by
  suffices ∀ d : ℕ, N ≤ p+d →
      Tendsto (fun n => descendants raw n m p) atTop (𝓝 (pathMass m p)) from
    this N (Nat.le_add_left _ _)
  intro d
  induction d generalizing p m with
  | zero =>
    intro hd
    rw [Nat.add_zero] at hd
    rw [h.pathMass_eq hm hd]
    exact h.raw_tendsto hm hd
  | succ d ih =>
    intro hd
    apply tendsto_nhds_limUnder
    refine ⟨∑ q ∈ children p, pathMass (3*m) q, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    change Tendsto (fun n => ∑ q ∈ children p, descendants raw n (3*m) q) _ _
    apply tendsto_finsetSum
    intro q hq
    have := child_gt hq
    exact ih (by linarith) (by omega) (by omega)

theorem pathMass_conserve (hm : 1 ≤ m) (hp : 2 ≤ p) :
    pathMass m p = ∑ q ∈ children p, pathMass (3*m) q := by
  apply tendsto_nhds_unique ((h.pathMass_tendsto hm hp).comp (tendsto_add_atTop_nat 1))
  exact tendsto_finsetSum _ fun q hq => h.pathMass_tendsto (by linarith)
    (hp.trans (child_gt hq).le)

theorem pathMass_nonneg (hm : 1 ≤ m) (hp : 2 ≤ p) :
    0 ≤ pathMass m p := by
  apply ge_of_tendsto (h.pathMass_tendsto hm hp)
  apply Eventually.of_forall
  intro n
  induction n generalizing p m with
  | zero => exact (weight_pos (one_pos.trans_le hm) (by exact_mod_cast
      (show 1 < p from hp))).le
  | succ n ih =>
    exact sum_nonneg fun q hq => ih (by linarith) (hp.trans (child_gt hq).le)

end Regular
end MillsMeasure
