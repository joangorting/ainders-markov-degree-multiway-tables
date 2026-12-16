import GammaCompatibility
import Two
import GammaSchedules

namespace GammaCompatibility
open Real Asymptotics Filter

/-- All branches use the single definition from QSpec. No dependence on new seeds. -/
theorem fixed_alphabets :
    (∀ q : ℕ, 2 ≤ q → (fun k => logb 2 (GammaQ.minDegCap q k)) =Θ[atTop]
      (fun k : ℕ => (k:ℝ) * ((q-1 : ℕ) : ℝ)^k)) ∧
    (∀ n : ℕ, 0 < n → GammaQ.minDegCap 2 (n+1) = 2^n) ∧
    (∀ k : ℕ, 33 ≤ k →
      3 / 10600 ≤ logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k) ∧
      logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k) ≤ logb 2 (4/3)/4 + logb 2 6 / 2^k) ∧
    1/1758 ≤ liminf (fun k : ℕ => logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k)) atTop := by
  refine ⟨Blind.theta_ge_two, Blind.binary, ?_, ?_⟩
  · intro k hk
    rw [degree_ternary k (by omega)]
    exact ExternalEight.interval k hk
  · have eq : (fun k : ℕ => logb 2 (GammaQ.minDegCap 3 k) / ((k:ℝ)*2^k)) =ᶠ[atTop]
        (fun k : ℕ => logb 2 (Fiber75.minDegCap k) / ((k:ℝ)*2^k)) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      rw [degree_ternary k hk]
    rw [liminf_congr eq]
    obtain ⟨c,le,t,_⟩ := Gamma.Dense.sqrt_schedule_optimal
    have d := (Gamma.Dense.rate_liminfs (s := Nat.sqrt) t).2.2
    exact le_trans (by linarith [Gamma.Dense.protectedConstant_lower]) d

#print axioms fixed_alphabets
end GammaCompatibility
