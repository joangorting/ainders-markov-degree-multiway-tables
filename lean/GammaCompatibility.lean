import QSpec
import Bridge79

/- Compatibility of the two published targets. Positive dimensions only. -/
namespace GammaCompatibility

theorem basis_ternary (n : ℕ) (M : Finset (GammaQ.Table 3 (n+1))) :
    GammaQ.basis M ↔ Spec79.basis M := by
  rw [GammaQ.basis_iff]
  rfl

theorem caps_ternary (n B : ℕ) :
    GammaQ.admits 3 (n+1) B ↔ Spec79.admits n B := by
  unfold GammaQ.admits Spec79.admits
  apply exists_congr
  intro M
  exact and_congr (basis_ternary n M) Iff.rfl

theorem degree_ternary (m : ℕ) (hm : 0 < m) :
    GammaQ.minDegCap 3 m = Fiber75.minDegCap m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have e (B : ℕ) : GammaQ.minDegCap 3 (n+1) ≤ B ↔ Fiber75.minDegCap (n+1) ≤ B :=
    (GammaQ.reference 3 (n+1) B).trans ((caps_ternary n B).trans (Bridge79.reference n B).symm)
  exact le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)

#print axioms basis_ternary
#print axioms caps_ternary
#print axioms degree_ternary

end GammaCompatibility
