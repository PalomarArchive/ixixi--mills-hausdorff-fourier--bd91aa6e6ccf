module

public import MillsMeasure.Paths
import MillsUncond.Main

/-! Nonemptiness uses the unconditional Mills theorem. The prime-counting
estimates needed for the gauge and the Fourier arguments are separate. -/
public section
open Set Filter
open scoped Topology
namespace MillsMeasure

theorem W₃_nonempty : W₃.Nonempty := by
  obtain ⟨A, ha, hm⟩ := MillsUncond.mills_exists'
  exact ⟨A, ha, fun n => Nat.prime_iff.mpr (hm ⟨n + 1, Nat.succ_pos n⟩)⟩

theorem K_nonempty : K.Nonempty := W₃_nonempty.image _

theorem shift_mem {A : ℝ} (h : A ∈ W₃) (n : ℕ) : A ^ (3^n : ℕ) ∈ W₃ := by
  refine ⟨one_lt_pow₀ h.1 (by positivity), fun k => ?_⟩
  rw [← pow_mul, show 3^n * exponent k = exponent (n+k) by
    unfold exponent
    rw [← pow_add, Nat.add_assoc]]
  exact h.2 _

theorem zero_mem_closure_K : 0 ∈ closure K := by
  obtain ⟨A, ha⟩ := W₃_nonempty
  have ht := (tendsto_pow_atTop_atTop_of_one_lt ha.1).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))
  exact mem_closure_of_tendsto (tendsto_inv_atTop_zero.comp ht)
    (.of_forall fun n => ⟨_, shift_mem ha n, rfl⟩)

theorem not_isClosed_K : ¬ IsClosed K := by
  intro hc
  have hz : 0 ∈ K := hc.closure_eq ▸ zero_mem_closure_K
  obtain ⟨A, ha, he⟩ := hz
  exact (inv_pos.mpr (one_pos.trans ha.1)).ne' he

end MillsMeasure
