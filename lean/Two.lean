import Blind
open Asymptotics Filter
namespace Blind
theorem theta_two : (fun m => Real.logb 2 (GammaQ.minDegCap 2 m)) =Θ[atTop]
    (fun m : ℕ => (m:ℝ) * ((2-1 : ℕ) : ℝ)^m) := by
  have val (m : ℕ) (hm : 2 ≤ m) : Real.logb 2 (GammaQ.minDegCap 2 m) = (m:ℝ) - 1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [Nat.succ_eq_add_one,binary n (by omega)]
    push_cast
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]; ring
  constructor
  · refine isBigO_iff.mpr ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    rw [val m hm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by linarith),abs_of_nonneg (by positivity)]
    simp
  · refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [eventually_ge_atTop 2] with m hm
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    rw [val m hm,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by linarith)]
    simp; linarith
/-- So the formula holds for every q ≥ 2. -/
theorem theta_ge_two (q : ℕ) (hq : 2 ≤ q) : (fun m => Real.logb 2 (GammaQ.minDegCap q m)) =Θ[atTop]
    (fun m : ℕ => (m:ℝ) * ((q-1 : ℕ) : ℝ)^m) := by
  rcases hq.eq_or_lt with h|h
  · subst h; exact theta_two
  · exact GammaQ.minDegCap_q_theta q h
#print axioms theta_ge_two
end Blind
