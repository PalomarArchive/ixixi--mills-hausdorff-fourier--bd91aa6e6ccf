module

public import MillsMeasure.Variance

/-! Dyadic count before absorbing logarithms in the pruning criterion. -/
@[expose] public noncomputable section
open Real Filter MillsRigidity
namespace MillsMeasure.Prune

theorem poor_count {c : ℝ} (hc : 1 < c) (ht : c ≤ 2) (hv : ShortVariance c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ Y : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, ¬ Good c 64 p ∧ Y ≤ p ∧ (p:ℝ) < 2*Y) →
      (S.card:ℝ) ≤ D*Y^(2-c)*(log Y)^2 := by
  obtain ⟨C,hC,hv⟩ := hv
  refine ⟨4096*C,by positivity,?_⟩
  filter_upwards [hv, eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by linarith : 0 < c-1)).eventually (eventually_gt_atTop 2)]
    with Y hV hy h9 S hs
  have hp : 0 < Y := by linarith
  let H := Y^(c-1)/4
  have hH : 0 < H := by unfold H; positivity
  apply le_of_mul_le_mul_right _ (show 0 < H^3/256 by positivity)
  calc
    _ ≤ C*Y^c*H*(log Y)^2 := (variance_lower hc ht hy h9 S hs).trans hV
    _ = 4096*C*Y^(2-c)*(log Y)^2*(H^3/256) := by
      have he : Y^c = Y^(2-c)*(Y^(c-1))^2 := by
        rw [← rpow_mul_natCast hp.le,← rpow_add hp]
        congr 1
        push_cast
        ring
      unfold H
      linear_combination C*(Y^(c-1)/4)*(log Y)^2 * he

end MillsMeasure.Prune
