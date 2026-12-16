import GammaOrder
import GammaEightBound

/- The explicit pointwise statement and the formulation using bases only.
   This file depends on the submitted Gamma modules and the review addendum. -/
namespace ExternalEight
open Real

open private SmithMarkov.normalized_upper from Growth in
theorem interval (m : ℕ) (hm : 33 ≤ m) :
    3 / 10600 ≤ Real.logb 2 (Fiber75.minDegCap m) / ((m : ℝ) * 2^m) ∧
    Real.logb 2 (Fiber75.minDegCap m) / ((m : ℝ) * 2^m) ≤
      Real.logb 2 (4/3) / 4 + Real.logb 2 6 / 2^m := by
  have hp : 0 < m := by omega
  refine ⟨?_, SmithMarkov.normalized_upper _ Bridge79.reference m hp⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 3 * (m : ℝ) * 2^m / 10600 := by ring
    _ ≤ _ := minDegCap_eight m hm

/-- For every dimension in range there is a basis. Every such basis
    contains a move obeying the explicit logarithmic lower bound. -/
theorem direct_basis (k : ℕ) (hk : 32 ≤ k) :
    (∃ M : Finset (Spec79.Table (k+1)), Spec79.basis M) ∧
    ∀ M : Finset (Spec79.Table (k+1)), Spec79.basis M →
      ∃ x ∈ M, 3 * ((k:ℝ)+1) * 2^(k+1) / 10600 ≤ logb 2 (Spec79.degree x) := by
  constructor
  · obtain ⟨M,hM,_⟩ := (Bridge79.reference k (Fiber75.minDegCap (k+1))).mp le_rfl
    exact ⟨M,hM⟩
  intro M hM
  have pos : 0 < Fiber75.minDegCap (k+1) :=
    lt_of_lt_of_le (by positivity) (Gamma.Dense.finite_bound _ Bridge79.reference k hk)
  have ex : ∃ x ∈ M, Fiber75.minDegCap (k+1) ≤ Spec79.degree x := by
    by_contra! h
    have adm : Spec79.admits k (Fiber75.minDegCap (k+1) - 1) := by
      refine ⟨M,hM,?_⟩
      intro x hx
      have := h x hx
      omega
    have := (Bridge79.reference _ _).mpr adm
    omega
  obtain ⟨x,hx,h⟩ := ex
  refine ⟨x,hx,?_⟩
  have lb := minDegCap_eight (k+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at lb
  exact lb.trans (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by positivity) (by exact_mod_cast h))

#check interval
#print axioms interval
#check direct_basis
#print axioms direct_basis
end ExternalEight
