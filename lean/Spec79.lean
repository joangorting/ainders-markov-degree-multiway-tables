import Mathlib.Tactic

/- Standalone targets for positive-dimensional ternary tables.
   The marginal index deletes one coordinate. A path is a list of signed increments.
   This file uses no definitions from the candidate proof. -/
namespace Spec79
abbrev Cell (n : ℕ) := Fin n → Fin 3
abbrev Table (n : ℕ) := Cell n → ℤ
abbrev Totals (n : ℕ) := Fin (n+1) → Cell n → ℤ
variable {n : ℕ}

def margin (a : Table (n+1)) : Totals n := fun i y =>
  ∑ t : Fin 3, a (i.insertNth (α := fun _ => Fin 3) t y)

def member (b : Totals n) (p : Table (n+1)) : Prop :=
  (∀ j, 0 ≤ p j) ∧ margin p = b

def degree (m : Table n) : ℕ := ∑ x, (m x).toNat

def joins (M : Finset (Table (n+1))) : Prop :=
  ∀ (b : Totals n) (p q : Table (n+1)), member b p → member b q →
    ∃ ms : List (Table (n+1)), (∀ u ∈ ms, u ∈ M ∨ -u ∈ M) ∧
      p + ms.sum = q ∧ ∀ j ≤ ms.length, member b (p + (ms.take j).sum)

def basis (M : Finset (Table (n+1))) : Prop :=
  (∀ m ∈ M, m ≠ 0 ∧ margin m = 0) ∧ joins M

def admits (n B : ℕ) : Prop :=
  ∃ M : Finset (Table (n+1)), basis M ∧ ∀ m ∈ M, degree m ≤ B

def Reference (D : ℕ → ℕ) : Prop :=
  ∀ n B, D (n+1) ≤ B ↔ admits n B

/- The factorial comparison, weights and statistical targets are omitted. -/
/- Vendored from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/
#print axioms Cell
#print axioms Table
#print axioms Totals
#print axioms margin
#print axioms member
#print axioms degree
#print axioms joins
#print axioms basis
#print axioms admits
#print axioms Reference

end Spec79
