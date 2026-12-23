module

public import MillsMeasure.Gauge
public import MillsMeasure.Cylinder
public import MillsMeasure.PrimeEstimates

/-! The weight of a finite path, before passing to the measure on infinite
paths. The bounds are uniform in the exponent m and include every prime
between the consecutive cubes. -/

@[expose] public noncomputable section
open Real Filter Finset
open scoped Topology
namespace MillsMeasure

def weight (m p : ℝ) : ℝ := width m p * R (log p)

def children (p : ℕ) := intervalPrimes ((p : ℝ)^3) (((p : ℝ)+1)^3)

theorem mem_children {p q : ℕ} :
    q ∈ children p ↔ Nat.Prime q ∧ p^3 < q ∧ q < (p+1)^3 := by
  unfold children intervalPrimes
  rw [← Nat.cast_pow, ← Nat.cast_add_one, ← Nat.cast_pow, Nat.floor_natCast,
      Nat.floor_natCast, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨h, hq⟩, hl⟩
    exact ⟨hq, lt_of_not_ge fun h' => hl ⟨h', hq⟩, h.lt_of_ne fun he =>
      Nat.Prime.not_prime_pow (by decide : 2 ≤ 3) (he ▸ hq)⟩
  · rintro ⟨hq, hl, hu⟩
    exact ⟨⟨hu.le,hq⟩, fun h => hl.not_ge h.1⟩

theorem weight_pos {m p : ℝ} (hm : 0 < m) (hp : 1 < p) : 0 < weight m p :=
  mul_pos (width_pos hm (one_pos.trans hp)) (R_pos (log_pos hp))

theorem R_mono {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) : R x ≤ R y := by
  have hp := one_pos.trans_le hx
  have hl := log_nonneg hx
  have h₃ := log_pos (show (1:ℝ) < 3 by norm_num)
  unfold R
  gcongr

theorem R_log_le {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ log x) (h : x ≤ y) :
    R (log y) ≤ y / x * R (log x) := by
  have hy := hx.trans_le h
  have hb : x⁻¹ ≤ exp (-1) := by
    rw [exp_neg]
    exact inv_anti₀ (exp_pos _) ((le_log_iff_exp_le hx).mp hl)
  have hi := inv_anti₀ hx h
  have ht := gauge_mono ⟨(inv_pos.mpr hy).le, hi.trans hb⟩ ⟨(inv_pos.mpr hx).le,hb⟩ hi
  rw [gauge, gauge, inv_inv, inv_inv] at ht
  field_simp at ht ⊢
  linarith

/-- A comparison using a common inflation factor F. This keeps all
products positive, including the factors in the lower estimate. -/
theorem child_weight_bounds {m p q F : ℝ} (hm : 1 ≤ m) (hp : 1 < p)
    (hL : 1 ≤ log p) (hl : p^3 ≤ q) (hu : q + 1 ≤ (p+1)^3)
    (hF : 1 ≤ F) (hs : p+1 ≤ p*F) :
    weight m p * (log p / p^2) ≤ F^4 * weight (3*m) q ∧
    weight (3*m) q ≤ F^5 * (weight m p * (log p / p^2)) := by
  have hm0 := one_pos.trans_le hm
  have hp0 := one_pos.trans hp
  have hF0 := one_pos.trans_le hF
  have hq := (pow_pos hp0 3).trans_le hl
  have hw := width_pos (show 0 < 3*m by positivity) hq
  have hwp := width_pos hm0 hp0
  have hR := R_pos (log_pos hp)
  have hlog : log (p^3) = 3 * log p := by rw [log_pow]; norm_num
  have h₃ : 1 ≤ log (p^3) := by rw [hlog]; linarith
  have hrl := R_mono h₃ (log_le_log (by positivity) hl)
  have hru := R_log_le (by positivity) h₃ hl
  rw [hlog, gauge_triple (log_pos hp)] at hrl hru
  have hq' : q / p^3 ≤ F^3 := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact (le_trans (lt_add_one _).le hu).trans (by gcongr)
  obtain ⟨ha, hb⟩ := parent_child_width hm hp0 hl hu
  have hub : width m p ≤ 3 * (p*F)^4 / p^2 * width (3*m) q := hb.trans (by gcongr)
  have hlb : 3 * p^4 / (p*F)^2 * width (3*m) q ≤ width m p :=
    le_trans (by gcongr) ha
  unfold weight
  constructor
  · calc
      _ ≤ 3 * (p*F)^4 / p^2 * width (3*m) q * R (log p) * (log p / p^2) := by gcongr
      _ = F^4 * (width (3*m) q * (3 * log p * R (log p))) := by field_simp
      _ ≤ _ := by gcongr
  · have hh := hru.trans (mul_le_mul_of_nonneg_right hq' (by positivity))
    calc
      _ ≤ width (3*m) q * (F^3 * (3 * log p * R (log p))) := by gcongr
      _ = F^5 * (3 * p^4 / (p*F)^2 * width (3*m) q * R (log p) * (log p / p^2)) := by
        field_simp
      _ ≤ _ := by gcongr

end MillsMeasure
