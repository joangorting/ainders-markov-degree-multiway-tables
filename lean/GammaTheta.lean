import GammaDenseFour
import GammaDenseStep

/-! The dense construction supplies the finite bound to GammaRecurrence. -/
namespace Gamma
namespace Dense

lemma Seed.shrink {k s t H : ℕ} (h : Seed k s H) (le : t ≤ s) : Seed k t H := by
  obtain ⟨X,b,f,v,a,z,F,i,dim,size,rest⟩ := h
  exact ⟨X,b,f,v,a,z,F,i,dim,le.trans size,rest⟩

theorem construct (k : ℕ) (hk : 32 ≤ k) : Seed k (face k) (5 ^ exponent k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [exponent]
    split <;> rename_i h
    · obtain ⟨hj,lt,up⟩ := root _ h
      obtain ⟨hr,hn,hd,hj',dim,hf,_⟩ := params k k.sqrt hj (Nat.sqrt_le k) up
      have main := (step _ _ _ _ _ hr hd hn hj' (ih _ lt hj)).shrink hf
      rw [← dim,← pow_mul] at main
      exact main
    rw [pow_one]
    exact padded k (face k) (by omega) (by unfold face; omega)

theorem finite_bound (D : ℕ → ℕ) (hD : Spec79.Reference D) (k : ℕ) (hk : 32 ≤ k) :
    5 ^ exponent k ≤ D (k+1) :=
  (construct k hk).force (by omega) D hD
end Dense

theorem theta_lower_bound (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, c * (k : ℝ) * 2^k ≤ Real.logb 2 (D k) := by
  refine ⟨1 / 2^1035,by positivity,?_⟩
  filter_upwards [Dense.rate_transfer D (Dense.finite_bound D hD)] with k hk
  rw [div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div]
  exact hk

theorem minDegCap_theta_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
      c * (k : ℝ) * 2^k ≤ Real.logb 2 (Fiber75.minDegCap k) :=
  theta_lower_bound _ Bridge79.reference

#check Gamma.theta_lower_bound
#check Gamma.minDegCap_theta_lower
#print axioms Dense.construct
#print axioms Dense.finite_bound
#print axioms theta_lower_bound
#print axioms minDegCap_theta_lower
end Gamma
