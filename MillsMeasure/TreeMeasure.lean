module

public import MillsMeasure.PathMass
public import MillsMeasure.Paths
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Construction of the path measures on the real line. We take a common
weak limit of discrete measures indexed by the *absolute* terminal level.
This makes the tree equations pass to the limit without changing filters. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
namespace MillsMeasure

def frame (j p : ℕ) : Set ℝ :=
  Icc (edge (exponent j) (p+1)) (edge (exponent j) p)

theorem exp_succ (j : ℕ) : (exponent (j+1) : ℝ) = 3 * (exponent j : ℝ) := by
  rw [show exponent (j+1) = exponent j * 3 from pow_succ 3 _]
  push_cast
  ring

theorem exp_ge_one (j : ℕ) : 1 ≤ (exponent j : ℝ) := by exact_mod_cast exponent_pos j

variable {p q j : ℕ}

theorem child_frame (hp : p.Prime) (hq : q ∈ children p) (j : ℕ) :
    frame (j+1) q ⊆ cylinder (exponent j) p := by
  obtain ⟨hpr,hl,hu⟩ := mem_children.mp hq
  have hm := one_pos.trans_le (exp_ge_one j)
  have hpr' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
  have ht : (q:ℝ)+1 < ((p:ℝ)+1)^3 := by
    exact lt_of_not_ge (exclude_endpoint hp hpr (by exact_mod_cast hu.le))
  have ha := edge_anti (show 0 < 3 * (exponent j : ℝ) by positivity)
  intro x hx
  rw [frame, exp_succ] at hx
  constructor
  · rw [← edge_cube hm (add_pos hpr' one_pos)]
    exact lt_of_lt_of_le (ha (add_pos hqr one_pos) (pow_pos (add_pos hpr' one_pos) _) ht) hx.1
  · rw [← edge_cube hm hpr']
    exact hx.2.trans (ha.antitoneOn (pow_pos hpr' _) hqr (by exact_mod_cast hl.le))

theorem frame_subset {p q : ℕ} (hp : 2 ≤ p) (hq : q ∈ children p) (j : ℕ) :
    frame (j+1) q ⊆ frame j p := by
  obtain ⟨hpr,hl,hu⟩ := mem_children.mp hq
  have hm := one_pos.trans_le (exp_ge_one j)
  have hpr' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hpr.pos
  have ha := (edge_anti (show 0 < 3 * (exponent j : ℝ) by positivity)).antitoneOn
  rw [frame, frame, exp_succ]
  apply Icc_subset_Icc
  · rw [← edge_cube hm (add_pos hpr' one_pos)]
    exact ha (add_pos hqr one_pos) (pow_pos (add_pos hpr' one_pos) _) (by exact_mod_cast hu)
  · rw [← edge_cube hm hpr']
    exact ha (pow_pos hpr' _) hqr (by exact_mod_cast hl.le)

def nodeMass (j p : ℕ) : ℝ≥0 := (pathMass (exponent j) p).toNNReal

def atoms : ℕ → ℕ → ℕ → FiniteMeasure ℝ
  | 0, j, p => ⟨nodeMass j p • Measure.dirac (edge (exponent j) p), by infer_instance⟩
  | n+1, j, p => ∑ q ∈ children p, atoms n (j+1) q

theorem eval_sum {ι : Type*} (s : Finset ι) (f : ι → FiniteMeasure ℝ) (A : Set ℝ) :
    (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp only [Finset.sum_insert hi, FiniteMeasure.coeFn_add, Pi.add_apply, ih]

theorem atoms_outside (hp : 2 ≤ p) (j n : ℕ) (A : Set ℝ) (hA : Disjoint A (frame j p)) :
    atoms n j p A = 0 := by
  induction n generalizing j p with
  | zero =>
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hx : edge (exponent j) p ∈ frame j p :=
      ⟨(sub_pos.mp (width_pos (one_pos.trans_le (exp_ge_one j)) hp')).le, le_rfl⟩
    have ho : edge (exponent j) p ∉ A := fun h => Set.disjoint_left.mp hA h hx
    rw [FiniteMeasure.null_iff_toMeasure_null]
    simp [atoms, Measure.dirac_apply, ho]
  | succ n ih =>
    rw [atoms, eval_sum]
    exact Finset.sum_eq_zero fun q hq => ih (hp.trans (child_gt hq).le) _
      (hA.mono_right (frame_subset hp hq _))

/-- The same ultrafilter is used for all nodes. -/
def terminal : Ultrafilter ℕ := Ultrafilter.of atTop

def approxNode (j p k : ℕ) : FiniteMeasure ℝ := atoms (k-j) j p
def tree (j p : ℕ) : FiniteMeasure ℝ :=
  limUnder (terminal : Filter ℕ) (approxNode j p)

namespace Regular
variable {N : ℕ} (h : Regular N)
include h

theorem nodeMass_conserve (hp : 2 ≤ p) (j : ℕ) :
    nodeMass j p = ∑ q ∈ children p, nodeMass (j+1) q := by
  apply NNReal.eq
  unfold nodeMass
  rw [Real.coe_toNNReal _ (h.pathMass_nonneg (exp_ge_one j) hp), NNReal.coe_sum,
    h.pathMass_conserve (exp_ge_one j) hp, ← exp_succ]
  exact Finset.sum_congr rfl fun q hq => (Real.coe_toNNReal _
    (h.pathMass_nonneg (exp_ge_one _) (hp.trans (child_gt hq).le))).symm

theorem atoms_mass (hp : 2 ≤ p) (j n : ℕ) : (atoms n j p).mass = nodeMass j p := by
  induction n generalizing j p with
  | zero =>
    apply ENNReal.coe_inj.mp
    rw [FiniteMeasure.ennreal_mass]
    simp [atoms]
  | succ n ih =>
    rw [h.nodeMass_conserve hp j, atoms, FiniteMeasure.mass, eval_sum]
    exact Finset.sum_congr rfl fun q hq => ih (hp.trans (child_gt hq).le) _

theorem tree_limit (hp : 2 ≤ p) (j : ℕ) :
    Tendsto (approxNode j p) (terminal : Filter ℕ) (𝓝 (tree j p)) ∧
    (tree j p).mass = nodeMass j p ∧ tree j p (frame j p)ᶜ = 0 := by
  obtain ⟨ν,hν,ht⟩ : ∃ ν ∈ {ρ : FiniteMeasure ℝ |
      ρ.mass ≤ nodeMass j p ∧ ρ (frame j p)ᶜ = 0},
      Tendsto (approxNode j p) (terminal : Filter ℕ) (𝓝 ν) := by
    simp only [Tendsto]
    rw [← Ultrafilter.coe_map]
    apply IsCompact.ultrafilter_le_nhds'
      (isCompact_setOfPred_finiteMeasure_le_of_isCompact _ (show IsCompact (frame j p)
        from isCompact_Icc))
    simp only [Ultrafilter.mem_map]
    exact Eventually.of_forall fun k =>
      ⟨(h.atoms_mass hp j (k-j)).le, atoms_outside hp j (k-j) _ disjoint_compl_left⟩
  have he : tree j p = ν := ht.limUnder_eq
  rw [he]
  refine ⟨ht, tendsto_nhds_unique ht.mass ?_, hν.2⟩
  exact tendsto_const_nhds.congr fun k => (h.atoms_mass hp j (k-j)).symm

theorem tree_conserve (hp : 2 ≤ p) (j : ℕ) :
    tree j p = ∑ q ∈ children p, tree (j+1) q := by
  apply tendsto_nhds_unique (h.tree_limit hp j).1
  have ht := tendsto_finsetSum (children p) fun q hq =>
    (h.tree_limit (hp.trans (child_gt hq).le) (j+1)).1
  apply ht.congr'
  have ht' : (terminal : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  filter_upwards [ht' (eventually_ge_atTop (j+1))] with k hk
  simp only [approxNode, show k-j = k-(j+1)+1 by omega, atoms]

end Regular
end MillsMeasure
