import Mathlib.Tactic
namespace Fiber75
abbrev T := Fin 3
abbrev X (n : ℕ) := Fin n → T
abbrev Tab (n : ℕ) := X n → ℤ
variable {n : ℕ}

def line (a : Tab n) (i : Fin n) (x : X n) :=
  a (Function.update x i 0) + a (Function.update x i 1) + a (Function.update x i 2)

def ker (a : Tab n) := ∀ i x, line a i x = 0

def rigid (a : Tab n) (u : X n) := ker a ∧ a u = 1 ∧
  ∀ z : Tab n, ker z → (∀ x, a x = 0 → z x = 0) → z u = 0 → ∀ x, z x = 0

def norm1 (a : Tab n) : ℤ := ∑ x, |a x|

def fiber (p q : Tab n) := (∀ x, 0 ≤ q x) ∧ ∀ i x, line q i x = line p i x

/-- All moves may be used in either orientation, inside each nonnegative fiber. -/
def connects (M : Set (Tab n)) := ∀ p q : Tab n, fiber p p → fiber p q →
  Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧
    (y - x ∈ M ∨ x - y ∈ M)) p q

def forced (p q : Tab n) :=
  p ≠ q ∧ (∀ x, p x = 0 ∨ q x = 0) ∧
  (∀ t, fiber p t ↔ t = p ∨ t = q) ∧
  ∀ M : Set (Tab n), connects M → q - p ∈ M ∨ p - q ∈ M

def Seed : Prop := ∃ (a : Tab 4) (u v : X 4),
  rigid a u ∧ a v = 8 ∧ norm1 a = 200

def Square : Prop := ∀ (n : ℕ) (a : Tab n) (u v : X n), rigid a u →
  ∃ (b : Tab (n+1)) (s t : X (n+1)), rigid b s ∧ |b t| = |a v| ^ 2 ∧
    2 * |a v| * norm1 a ≤ norm1 b

def Lift : Prop := ∀ (n : ℕ) (a : Tab n) (u : X n), 0 < n → rigid a u →
  ∃ p q : Tab (n+1), forced p q ∧ norm1 (q - p) = 2 * norm1 a

def Five : Prop := ∃ p q : Tab 5, forced p q ∧ norm1 (q - p) = 400

def Growth : Prop := ∀ r : ℕ, ∃ p q : Tab (r+5), forced p q ∧
  2 * (25 * 2^r * 8^(2^r)) ≤ norm1 (q - p)

/- Vendored from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/
#print axioms T
#print axioms X
#print axioms Tab
#print axioms line
#print axioms ker
#print axioms rigid
#print axioms norm1
#print axioms fiber
#print axioms connects
#print axioms forced
#print axioms Seed
#print axioms Square
#print axioms Lift
#print axioms Five
#print axioms Growth

end Fiber75
