import GammaDenseFour
/-! An integer PLU identity verifies the sign and normalization of the
maximal minors. The extra coordinate row is prepended. -/
namespace Gamma.Dense.FourCheck
open Matrix Fiber75 Finset
abbrev M := Matrix (Fin 16) (Fin 16) ℤ

def binary (m : ℕ) : Bit := ⟨m%2,Nat.mod_lt _ (by decide)⟩
def entry (i j : ℕ) : ℤ :=
  binFactor (digit (i/27)) (binary (j/8)) * binFactor (digit (i/9)) (binary (j/4)) *
    binFactor (digit (i/3)) (binary (j/2)) * binFactor (digit i) (binary j)
def rectangular : Matrix (Fin 15) (Fin 16) ℤ :=
  Matrix.of fun i j => entry (rows4 i) j
def square : M := Matrix.of (Fin.cons (Pi.single 9 1) (fun i : Fin 15 => rectangular i))

private def perm : Equiv.Perm (Fin 16) :=
  Equiv.swap 0 2 *
  Equiv.swap 1 9 *
  Equiv.swap 2 7 *
  Equiv.swap 3 4 *
  Equiv.swap 5 8 *
  Equiv.swap 6 8 *
  Equiv.swap 7 10 *
  Equiv.swap 9 10 *
  Equiv.swap 13 14 *
  Equiv.swap 14 15

-- Each hexadecimal digit encodes one matrix entry plus 4. The
-- least significant digit of a row is column zero.
private def unpack (codes : Fin 16 → ℕ) : M :=
  Matrix.of fun i j => Int.ofNat ((codes i / 16^j.val) % 16) - 4

private def lower : M := unpack ![
  0x4444444444444445, 0x4444444444444454, 0x4444444444444544, 0x4444444444445444,
  0x4444444444454444, 0x4444444444554345, 0x4444444445444444, 0x4444444454344454,
  0x4444444544444444, 0x4444445444444444, 0x4444454444554444, 0x4444555455444444,
  0x4445455544444444, 0x4455444444444444, 0x4543445544444444, 0x5444444444444444]

private def upper : M := unpack ![
  0x5555555555555555, 0x4444545444445454, 0x4444444455445544, 0x4444444444445444,
  0x4443444444434444, 0x3334334444344444, 0x4444444445444444, 0x3334233454444444,
  0x4444444544444444, 0x4444445444444444, 0x5555554444444444, 0x5543544444444444,
  0x3333444444444444, 0x5454444444444444, 0x3344444444444444, 0x5444444444444444]

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

private def sum16 (f : Fin 16 → ℤ) :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15
private lemma sum_eq (f : Fin 16 → ℤ) : ∑ i, f i = sum16 f := by
  simp [Fin.sum_univ_succ,sum16,add_assoc]

private lemma factors : square.submatrix perm id = lower * upper := by
  let p : Fin 16 → Fin 16 := ![2,9,7,4,3,8,5,10,6,0,1,11,12,14,15,13]
  have ep : ∀ i, perm i = p i := by
    unfold p
    decide +kernel
  have check : ∀ i j, square (p i) j = sum16 (fun k => lower i k * upper k j) := by
    unfold p
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  rw [submatrix_apply,ep,mul_apply,sum_eq]
  exact check i j

private lemma sign : Equiv.Perm.sign perm = 1 := by
  unfold perm
  rw [Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 16) ≠ 2),
    Equiv.Perm.sign_swap (by decide : (1 : Fin 16) ≠ 9),
    Equiv.Perm.sign_swap (by decide : (2 : Fin 16) ≠ 7),
    Equiv.Perm.sign_swap (by decide : (3 : Fin 16) ≠ 4),
    Equiv.Perm.sign_swap (by decide : (5 : Fin 16) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (6 : Fin 16) ≠ 8),
    Equiv.Perm.sign_swap (by decide : (7 : Fin 16) ≠ 10),
    Equiv.Perm.sign_swap (by decide : (9 : Fin 16) ≠ 10),
    Equiv.Perm.sign_swap (by decide : (13 : Fin 16) ≠ 14),
    Equiv.Perm.sign_swap (by decide : (14 : Fin 16) ≠ 15)]
  norm_num

theorem unit_det : square.det = 1 := by
  have lo : lower.IsLowerTriangular := by
    have h : ∀ i j : Fin 16, j ≤ i ∨ lower i j = 0 := by
      intro i; fin_cases i <;> decide +kernel
    exact fun i j lt => (h i j).resolve_left (not_le_of_gt lt)
  have up : upper.IsUpperTriangular := by
    have h : ∀ i j : Fin 16, i ≤ j ∨ upper i j = 0 := by
      intro i; fin_cases i <;> decide +kernel
    exact fun i j lt => (h i j).resolve_left (not_le_of_gt lt)
  have ld : lower.det = 1 := by
    rw [det_of_isLowerTriangular _ lo]
    exact prod_eq_one fun i _ => (show ∀ j, lower j j = 1 by decide +kernel) i
  have ud : upper.det = 1 := by
    rw [det_of_isUpperTriangular up]
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have e := congrArg Matrix.det factors
  rw [det_permute,sign,det_mul,ld,ud] at e
  simpa using e

theorem solve : square *ᵥ cofs = Pi.single 0 1 := by
  have check : ∀ i, sum16 (fun j => square i j * cofs j) = (Pi.single 0 1 : Fin 16 → ℤ) i := by
    decide +kernel
  funext i
  exact (sum_eq _).trans (check i)

/-- The signed maximal minor after deleting column j, in zero-based indexing. -/
theorem signed_minors (j : Fin 16) :
    (-1 : ℤ) ^ j.val * (rectangular.submatrix id j.succAbove).det = cofs j := by
  have e := congrArg square.adjugate.mulVec solve
  rw [mulVec_mulVec,adjugate_mul,unit_det,one_smul,one_mulVec,mulVec_single_one] at e
  have a : square.adjugate j 0 = cofs j := congrFun e.symm j
  rw [adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_zero,Fin.val_zero,zero_add] at a
  have eq : square.submatrix Fin.succ j.succAbove = rectangular.submatrix id j.succAbove := by
    ext x y
    simp [square]
  rwa [eq] at a

#print axioms unit_det
#print axioms signed_minors
end Gamma.Dense.FourCheck
