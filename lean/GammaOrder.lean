import GammaTheta
import Growth

/-! Combine both bounds in Mathlib's asymptotics notation. -/
namespace Gamma
open Filter Real Asymptotics

open private SmithMarkov.normalized_upper from Growth in
theorem theta_order (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    (fun k : ℕ => Real.logb 2 (D k)) =Θ[atTop] (fun k => (k : ℝ) * 2^k) := by
  obtain ⟨c,hc,low⟩ := theta_lower_bound D hD
  constructor
  · apply isBigO_iff.mpr
    refine ⟨logb 2 (4/3) / 4 + logb 2 6,?_⟩
    filter_upwards [low,eventually_gt_atTop 0] with k hk h
    have hu := SmithMarkov.normalized_upper D hD k h
    have up := hu.trans (add_le_add_right
      (div_le_self (logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 6))
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))) _)
    have pos : 0 ≤ logb 2 (D k) := le_trans (by positivity) hk
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).mp up
  apply isBigO_iff.mpr
  refine ⟨c⁻¹,?_⟩
  filter_upwards [low] with k hk
  have pos : 0 ≤ logb 2 (D k) := le_trans (by positivity) hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,abs_of_nonneg (by positivity),
    le_inv_mul_iff₀ hc,← mul_assoc]
  exact hk

theorem minDegCap_theta :
    (fun k : ℕ => Real.logb 2 (Fiber75.minDegCap k)) =Θ[atTop] (fun k => (k : ℝ) * 2^k) :=
  theta_order _ Bridge79.reference

#check Gamma.minDegCap_theta
#print axioms theta_order
#print axioms minDegCap_theta
end Gamma
