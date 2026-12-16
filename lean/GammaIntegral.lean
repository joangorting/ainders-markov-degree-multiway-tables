import GammaBulk
/-! Integral certificates for the dense construction. -/
namespace Gamma.Integral
open Matrix Finset

variable {α β γ : Type}

/-- An integral left inverse of the one-letter interior matrix induces
an integral left inverse on every product interior. -/
def power (n : ℕ) (R : Matrix α β ℤ) : Matrix (Fin n → α) (Fin n → β) ℤ :=
  Matrix.of fun x y => ∏ i, R (x i) (y i)

lemma mul [Fintype β] (n) (R : Matrix α β ℤ) (S : Matrix β γ ℤ) :
    power n R * power n S = power n (R * S) := by
  ext a b
  simp only [power,of_apply,mul_apply,Fintype.prod_sum,prod_mul_distrib]

lemma integral_inverse [Fintype α] [DecidableEq α] [DecidableEq β] (n)
    (R : Matrix α β ℤ) (L : Matrix β α ℤ) (inv : L * R = 1) :
    power n L * power n R = 1 := by
  rw [mul,inv]
  ext i j
  simp only [power,of_apply,one_apply,Fintype.prod_ite_zero,prod_const_one,← funext_iff]

variable [Fintype α] [DecidableEq α]
/-- Exchange two singleton measurements. A unit start determinant
fixes both the endpoint determinant and its marked content. -/
theorem end_mark (M : Matrix α α ℤ) (m a b : α) (y : α → ℤ)
    (start : M m = Pi.single a 1) (unit : |M.det| = 1)
    (sol : M *ᵥ y = Pi.single m 1) :
    let N := M.updateRow m (Pi.single b 1)
    |N.det| = |y b| ∧ (univ.gcd fun j => N.adjugate j m) = 1 := by
  have H := congrArg M.adjugate.mulVec sol
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_single_one] at H
  let N := M.updateRow m (Pi.single b 1)
  have he : N.det = M.det * y b := by
    rw [← adjugate_apply]
    exact (congrFun H b).symm
  have hu : N.adjugate a m = M.det := by
    rw [adjugate_apply]
    simp [N,← start]
  refine ⟨?_,?_⟩
  · rw [he,abs_mul,unit,one_mul]
  let g := univ.gcd fun j => N.adjugate j m
  have hg : g ∣ M.det := hu ▸ (show g ∣ N.adjugate a m from gcd_dvd (mem_univ a))
  have gd : g ∣ (1:ℤ) := by
    rw [← unit]
    rcases le_total 0 M.det with h|h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h,dvd_neg]
  exact Int.dvd_antisymm (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
    zero_le_one gd (one_dvd _)

#print axioms integral_inverse
#print axioms end_mark
end Gamma.Integral
