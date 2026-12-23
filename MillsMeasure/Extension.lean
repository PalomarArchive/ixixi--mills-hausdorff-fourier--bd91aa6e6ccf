module

public import MillsMeasure.FourierStages
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! On a sufficiently large dyadic block, the new test is precisely
primality and the previous tests are constant between consecutive cubes. -/
@[expose] public noncomputable section
open Real Set Filter MeasureTheory
namespace MillsMeasure

def parent (n : ℕ) := Nat.nthRoot 3 n

theorem parent_le (n : ℕ) : parent n ^ 3 ≤ n :=
  Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))

theorem parent_mono : Monotone parent :=
  fun i j hij => (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr ((parent_le i).trans hij)

theorem parent_label {A : ℝ} (ha : 0 < A) (j : ℕ) :
    parent (label A (j+1)) = label A j := by
  have he : A ^ exponent (j+1) = (A ^ exponent j)^3 := by
    rw [← pow_mul, show exponent (j+1) = exponent j * 3 from pow_succ 3 _]
  unfold label parent
  rw [he]
  apply Nat.nthRoot_eq_of_le_of_lt
  · rw [Nat.le_floor_iff (by positivity),Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  · rw [Nat.floor_lt (by positivity),Nat.cast_pow,Nat.cast_add_one]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)

def Starts (S : Set ℝ) (k : ℕ) : Prop :=
  (S = K ∧ k = 0) ∨ ∃ p ∈ labels K k, S = prefixSet k p

theorem Admissible.starts {S : Set ℝ} (h : Admissible S) : ∃ k, Starts S k := by
  rcases h with rfl | ⟨k,p,hp,rfl⟩
  · exact ⟨0,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨k,Or.inr ⟨p,hp,rfl⟩⟩

variable {S : Set ℝ} {j k i N : ℕ}

theorem Starts.admissible (h : Starts S k) : Admissible S :=
  h.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr ⟨k,hh⟩)

theorem Starts.full (h : Starts S k) (hj : k ≤ j) (hi : i ∈ labels S j) :
    prefixSet j i ⊆ S := by
  rcases h with ⟨rfl,_⟩ | ⟨p,hp,rfl⟩
  · exact inter_subset_left
  · exact fun _ hx => ⟨hx.1,prefix_inside hj hi hp.1 hx.2⟩

theorem previous_test (h : S ⊆ K) (hi : i ∈ labels S (j+1)) :
    parent i ∈ labels S j ∧ Nat.Prime i := by
  obtain ⟨x,hx,hc⟩ := hi.2
  obtain ⟨A,ha,rfl⟩ := h hx
  have he : label A (j+1) = i := (mem_cylinder_iff (one_pos.trans ha.1) hi.1 _).mp hc
  rw [← he,parent_label (one_pos.trans ha.1)]
  exact ⟨⟨(ha.2 j).pos,_,hx,(mem_cylinder_iff (one_pos.trans ha.1) (ha.2 j).pos j).mpr rfl⟩,
    ha.2 _⟩

theorem Regular.new_test (r : Regular N) (hs : SchoenfeldInput)
    (h : Starts S k) (hj : k ≤ j) (hi : N ≤ i) :
    i ∈ labels S (j+1) ↔ parent i ∈ labels S j ∧ Nat.Prime i := by
  refine ⟨previous_test h.admissible.subset,?_⟩
  rintro ⟨hp,hi'⟩
  have hq := to_K_label h.admissible.subset (⟨_,hp⟩ : labels S j)
  have hpr := label_prime h.admissible.subset (⟨_,hp⟩ : labels S j)
  have hc : i ∈ children (parent i) := by
    refine mem_children.mpr ⟨hi',lt_of_le_of_ne (parent_le i) ?_,
      Nat.lt_pow_nthRoot_add_one (by decide) _⟩
    exact fun he => Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) (he.symm ▸ hi')
  have ht : 0 < node (j+1) i univ := by
    rw [r.node_univ hi'.two_le,r.pathMass_eq (exp_ge_one _) hi]
    exact ENNReal.ofReal_pos.mpr (r.mass_pos (exp_ge_one _) hi)
  rw [← r.node_restrict hpr hc,node_exact_of_input hs hq,Measure.restrict_apply_univ,
    Measure.restrict_apply (show MeasurableSet (cylinder (exponent (j+1)) i) from measurableSet_Ioc)] at ht
  obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero ht.ne'
  exact ⟨hi'.pos,x,h.full hj hp hy,hx⟩

theorem parent_scale (h : S ⊆ K) (hi : parent i ∈ labels S j) :
    (2:ℝ)^(exponent j) ≤ i := by
  obtain ⟨A,ha,he⟩ := prefix_label (to_K_label h (⟨_,hi⟩ : labels S j))
  have ha₀ := one_pos.trans ha.1
  have h₁ : (2:ℝ) ≤ A^3 := (show (2:ℝ) ≤ label A 0 by exact_mod_cast
    (ha.2 0).two_le).trans (Nat.floor_le (by positivity))
  have h₂ := pow_le_pow_left₀ (by norm_num) h₁ (exponent j)
  have h₃ : A ^ exponent j < (parent i:ℝ)+1 := by
    have he' : label A j = parent i := he
    rw [← he']
    exact Nat.lt_floor_add_one _
  have ha' := one_pos.trans ha.1
  rw [← pow_mul,mul_comm,pow_mul] at h₂
  have ht := h₂.trans_lt (pow_lt_pow_left₀ h₃ (by positivity) (by decide))
  have ht' : 2^exponent j < (parent i+1)^3 := by exact_mod_cast ht
  have h₄ : 2^(3^j) ≤ parent i := by
    rw [show exponent j = 3^j*3 from pow_succ 3 j,pow_mul] at ht'
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hn =>
      ht'.not_ge (Nat.pow_le_pow_left hn _))
  rw [show exponent j = 3^j*3 from pow_succ 3 j,pow_mul]
  exact_mod_cast (Nat.pow_le_pow_left h₄ 3).trans (parent_le i)

end MillsMeasure
