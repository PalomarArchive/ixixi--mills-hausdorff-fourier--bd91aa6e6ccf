module

public import MillsMeasure.Cylinder
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Closed approximations to the floor conditions. Level n in Lean corresponds
to test j = n + 1 in the paper, starting with the cube. -/
@[expose] public noncomputable section
open Real Set
namespace MillsMeasure

def exponent (n : ℕ) : ℕ := 3 ^ (n + 1)
def W₃ : Set ℝ := {A | 1 < A ∧ ∀ n, Nat.Prime ⌊A ^ exponent n⌋₊}
def K : Set ℝ := (fun A : ℝ => A⁻¹) '' W₃

theorem exponent_pos (n : ℕ) : 0 < exponent n := by unfold exponent; positivity

theorem mem_cylinder_iff {A : ℝ} {p : ℕ} (hA : 0 < A) (hp : 0 < p) (n : ℕ) :
    A⁻¹ ∈ cylinder (exponent n) p ↔ ⌊A ^ exponent n⌋₊ = p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hm : 0 < (exponent n : ℝ) := by exact_mod_cast exponent_pos n
  have hp1 := add_pos hp' one_pos
  simp only [cylinder, mem_Ioc, edge, one_div, rpow_neg hp'.le, rpow_neg hp1.le,
    inv_lt_inv₀ (rpow_pos_of_pos hp1 _) hA, inv_le_inv₀ hA (rpow_pos_of_pos hp' _),
    lt_rpow_inv_iff_of_pos hA.le hp1.le hm, rpow_inv_le_iff_of_pos hp'.le hA.le hm,
    rpow_natCast, Nat.floor_eq_iff (pow_nonneg hA.le _), and_comm]

/-- A putative right endpoint forces the next label to be a cube or one less. -/
theorem exclude_endpoint {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : (q : ℝ) ≤ ((p : ℝ) + 1)^3) (hu : ((p : ℝ)+1)^3 ≤ (q : ℝ)+1) : False := by
  have h₁ : q ≤ (p + 1)^3 := by exact_mod_cast hl
  have h₂ : (p + 1)^3 ≤ q + 1 := by exact_mod_cast hu
  rcases h₁.eq_or_lt with e | h
  · rw [e] at hq
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) hq
  have he : q = p * (p^2 + 3*p + 3) := by
    have h₃ : (p + 1)^3 = p * (p^2 + 3*p + 3) + 1 := by ring
    omega
  rw [he] at hq
  exact Nat.not_prime_mul hp.ne_one (by omega) hq

private def bands (B : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ p ∈ (Finset.range (⌊B ^ exponent n⌋₊ + 1)).filter Nat.Prime,
    (fun A : ℝ => A ^ exponent n) ⁻¹' Icc (p : ℝ) (p + 1)

private theorem bands_closed (B : ℝ) (n : ℕ) : IsClosed (bands B n) :=
  isClosed_biUnion_finset fun _ _ => isClosed_Icc.preimage (continuous_id.pow _)

private theorem mem_bands {B A : ℝ} {n : ℕ} :
    A ∈ bands B n ↔ ∃ p : ℕ, p ≤ ⌊B ^ exponent n⌋₊ ∧ Nat.Prime p ∧
      (p : ℝ) ≤ A ^ exponent n ∧ A ^ exponent n ≤ (p : ℝ)+1 := by
  simp [bands, and_assoc, and_left_comm, and_comm]

theorem compact_base (B : ℝ) : IsCompact (W₃ ∩ Icc 1 B) := by
  have he : W₃ ∩ Icc 1 B = Icc 1 B ∩ ⋂ n, bands B n := by
    ext A
    constructor
    · rintro ⟨⟨hA, h⟩, hB⟩
      have ha := one_pos.trans hA
      exact ⟨hB, mem_iInter.mpr fun n => mem_bands.mpr
        ⟨_, Nat.floor_mono (pow_le_pow_left₀ ha.le hB.2 _), h n,
          Nat.floor_le (pow_nonneg ha.le _), (Nat.lt_floor_add_one _).le⟩⟩
    · rintro ⟨hB, ht⟩
      have H := fun n => mem_bands.mp (mem_iInter.mp ht n)
      have ha := one_pos.trans_le hB.1
      have h : ∀ n, Nat.Prime ⌊A ^ exponent n⌋₊ := by
        intro n
        obtain ⟨p, -, hp, hl, hu⟩ := H n
        obtain ⟨q, -, hq, hq₁, hq₂⟩ := H (n + 1)
        have hu' : A ^ exponent n < (p : ℝ) + 1 := by
          apply hu.lt_of_ne
          intro eq
          have hs : A ^ exponent (n + 1) = ((p : ℝ) + 1)^3 := by
            rw [← eq, ← pow_mul, show exponent (n + 1) = exponent n * 3 from pow_succ 3 _]
          rw [hs] at hq₁ hq₂
          exact exclude_endpoint hp hq hq₁ hq₂
        rwa [(Nat.floor_eq_iff (pow_nonneg ha.le _)).mpr ⟨hl, hu'⟩]
      refine ⟨⟨hB.1.lt_of_ne ?_, h⟩, hB⟩
      rintro rfl
      exact Nat.not_prime_one (by simpa using h 0)
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter (bands_closed B))

/-- Fixing a label at any level fixes its whole prefix. -/
theorem compact_section (n p : ℕ) :
    IsCompact ((fun A : ℝ => A⁻¹) '' {A ∈ W₃ | ⌊A ^ exponent n⌋₊ = p}) := by
  have he : {A ∈ W₃ | ⌊A ^ exponent n⌋₊ = p} =
      (W₃ ∩ Icc 1 ((p : ℝ)+1)) ∩
        (fun A : ℝ => A ^ exponent n) ⁻¹' Icc (p : ℝ) (p + 1) := by
    ext A
    constructor
    · rintro ⟨hw, hf⟩
      have ha := one_pos.trans hw.1
      obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff (pow_nonneg ha.le _)).mp hf
      exact ⟨⟨hw, hw.1.le, (le_self_pow₀ hw.1.le (exponent_pos n).ne').trans hu.le⟩, hl, hu.le⟩
    · rintro ⟨⟨hw, -⟩, hl, hu⟩
      have ha := one_pos.trans hw.1
      refine ⟨hw, (Nat.floor_eq_iff (pow_nonneg ha.le _)).mpr ⟨hl, hu.lt_of_ne ?_⟩⟩
      intro heq
      change A ^ exponent n = (p : ℝ) + 1 at heq
      have h := hw.2 (n + 1)
      rw [show exponent (n + 1) = exponent n * 3 from pow_succ 3 _, pow_mul, heq,
        ← Nat.cast_succ, ← Nat.cast_pow, Nat.floor_natCast] at h
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) h
  rw [he]
  apply ((compact_base _).inter_right (isClosed_Icc.preimage
    (show Continuous (fun A : ℝ => A ^ exponent n) from continuous_id.pow _))).image_of_continuousOn
  exact continuousOn_id.inv₀ (fun A h => (one_pos.trans h.1.1.1).ne')

theorem compact_cylinder (n : ℕ) {p : ℕ} (hp : 0 < p) :
    IsCompact (K ∩ cylinder (exponent n) p) := by
  have he : K ∩ cylinder (exponent n) p =
      (fun A : ℝ => A⁻¹) '' {A ∈ W₃ | ⌊A ^ exponent n⌋₊ = p} := by
    ext x
    constructor
    · rintro ⟨⟨A, hw, rfl⟩, hx⟩
      exact ⟨A, ⟨hw, (mem_cylinder_iff (one_pos.trans hw.1) hp n).mp hx⟩, rfl⟩
    · rintro ⟨A, ⟨hw, h⟩, rfl⟩
      exact ⟨⟨A, hw, rfl⟩, (mem_cylinder_iff (one_pos.trans hw.1) hp n).mpr h⟩
  rw [he]
  exact compact_section n p

theorem measurable_K : MeasurableSet K := by
  have h : K = ⋃ p : ℕ, (fun A : ℝ => A⁻¹) '' {A ∈ W₃ | ⌊A ^ exponent 0⌋₊ = p} := by
    ext x
    constructor
    · rintro ⟨A, hw, rfl⟩
      exact mem_iUnion.mpr ⟨_, A, ⟨hw, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨p, A, ⟨hw, -⟩, rfl⟩ := mem_iUnion.mp hx
      exact ⟨A, hw, rfl⟩
  rw [h]
  exact MeasurableSet.iUnion fun p => (compact_section 0 p).measurableSet

end MillsMeasure
