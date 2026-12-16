import GammaCompatibility
import SevenPointwise
import SeedSeven
namespace GammaCompatibility
open Real Filter Gamma.Dense

theorem certificate_seven : 1/99 ≤ protectedConstant :=
  SevenBounds.lower Seven.witness

theorem pointwise_seven (k : ℕ) (hk : 33 ≤ k) :
    1/322 ≤ logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k) := by
  rw [degree_ternary k (by omega)]
  exact SevenBounds.pointwise Seven.witness k hk

theorem liminf_seven :
    1/198 ≤ liminf (fun k : ℕ =>
      logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k)) atTop := by
  have eq : (fun k : ℕ => logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k)) =ᶠ[atTop]
      (fun k : ℕ => logb 2 (Fiber75.minDegCap k) / ((k:ℝ)*2^k)) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [degree_ternary k hk]
  rw [liminf_congr eq]
  exact SevenBounds.asymptotic Seven.witness

theorem matrix_seven :
    1/99 ≤ liminf (fun k : ℕ =>
      logb 2 (GammaCorollaries.chi_cube k) / ((k:ℝ)*2^k)) atTop ∧
    1/99 ≤ liminf (fun k : ℕ =>
      logb 2 (GammaCorollaries.kappaW_star k) / ((k:ℝ)*2^k)) atTop := by
  have h := rate_liminfs (s := face) protectedRate_tendsto
  exact ⟨certificate_seven.trans h.1,certificate_seven.trans h.2.1⟩

#print axioms certificate_seven
#print axioms pointwise_seven
#print axioms liminf_seven
#print axioms matrix_seven
end GammaCompatibility
