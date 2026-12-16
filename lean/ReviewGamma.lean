import GammaOrder
import GammaGrowth
import GammaIntegral
import GammaDenseCofactors

/- Reviewer corollary. Export a pointwise sandwich instead of hiding
   the starting dimension and the constant under an asymptotic filter. -/
namespace ExternalReview
set_option exponentiation.threshold 2048
open Real

open private SmithMarkov.normalized_upper from Growth in
theorem sandwich (m : ℕ) (hm : 33 ≤ m) :
    (m : ℝ) * 2^m / 2^1035 ≤ logb 2 (Fiber75.minDegCap m) ∧
    logb 2 (Fiber75.minDegCap m) / ((m : ℝ) * 2^m) ≤
      logb 2 (4/3) / 4 + logb 2 6 / 2^m := by
  refine ⟨?_, SmithMarkov.normalized_upper _ Bridge79.reference m (by omega)⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have f := Gamma.Dense.finite_bound _ Bridge79.reference j (by omega)
  have le : 2 ^ Gamma.Dense.exponent j ≤ Fiber75.minDegCap (j+1) :=
    le_trans (Nat.pow_le_pow_left (by decide) _) f
  have b := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ)^Gamma.Dense.exponent j ≤ Fiber75.minDegCap (j+1) by exact_mod_cast le)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at b
  apply le_trans _ b
  apply (div_le_iff₀ (by positivity)).mpr
  have t : (j+1)*2^(j+1) ≤ Gamma.Dense.exponent j * 2^1035 := by
    rw [pow_succ,← mul_assoc,show (1035:ℕ)=1034+1 by decide,pow_succ,← mul_assoc,mul_comm (Gamma.Dense.exponent j)]
    exact Nat.mul_le_mul_right 2 (le_trans (Nat.mul_le_mul_right _ (by omega)) (Gamma.Dense.rate j))
  exact_mod_cast t

/-- Lower certificate restated without any reference-degree assumption.
    Every Markov basis actually contains a move at least this large. -/
theorem every_basis (k : ℕ) (hk : 32 ≤ k) (M : Finset (Spec79.Table (k+1)))
    (hM : Spec79.basis M) :
    ∃ move ∈ M, 5 ^ Gamma.Dense.exponent k ≤ Spec79.degree move := by
  have B := Gamma.Dense.finite_bound _ Bridge79.reference k hk
  have positive : 0 < 5 ^ Gamma.Dense.exponent k := by positivity
  by_contra! h
  have adm : Spec79.admits k (5 ^ Gamma.Dense.exponent k - 1) := by
    refine ⟨M,hM,?_⟩
    intro x hx
    have := h x hx
    omega
  have := (Bridge79.reference _ _).mpr adm
  omega

#print axioms every_basis
#print axioms sandwich
#check Gamma.minDegCap_theta
#print axioms Gamma.minDegCap_theta
#check Bridge79.reference
#print axioms Bridge79.reference
end ExternalReview

open Lean
set_option maxHeartbeats 60000000 in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Gamma" then
      logInfo m!"MODULE {mod} {data.constNames.size}"
      for name in data.constNames do
        let deps ← collectAxioms name
        for a in deps do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {name}"
        count := count + 1
  logInfo m!"CENSUS {count}"
