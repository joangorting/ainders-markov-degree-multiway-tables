import Mathlib.Tactic
/- Adapted from FiberCert and CircuitTransfer. See FIBERCERT_LICENSE. -/
namespace GammaQ
abbrev Cell (q n : ℕ) := Fin n → Fin q
abbrev Table (q n : ℕ) := Cell q n → ℤ
variable {q n b : ℕ}

def line {R : Type*} [AddCommMonoid R] (a : Cell q n → R) (i : Fin n) (x : Cell q n) :=
  ∑ t, a (Function.update x i t)
def kerR {R : Type*} [AddCommMonoid R] (a : Cell q n → R) := ∀ i x, line a i x = 0
abbrev kerZ (a : Table q n) := kerR a
def norm1 (a : Table q n) : ℤ := ∑ x, |a x|
def degree (a : Table q n) : ℕ := ∑ x, (a x).toNat
def fiber (p v : Table q n) := (∀ x, 0 ≤ v x) ∧ ∀ i x, line v i x = line p i x

def connects (M : Set (Table q n)) := ∀ p v : Table q n, fiber p p → fiber p v →
  Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧
    (y - x ∈ M ∨ x - y ∈ M)) p v

def basis (M : Finset (Table q n)) := (∀ m ∈ M, m ≠ 0 ∧ kerZ m) ∧ connects (M : Set (Table q n))
def admits (q n B : ℕ) := ∃ M : Finset (Table q n), basis M ∧ ∀ m ∈ M, degree m ≤ B

def margin (a : Table q (n+1)) (i : Fin (n+1)) (x : Cell q n) :=
  ∑ t, a (i.insertNth (α := fun _ => Fin q) t x)

lemma indexed (a : Table q (n+1)) (i : Fin (n+1)) (x : Cell q (n+1)) :
    margin a i (i.removeNth x) = line a i x := by simp [margin,line]

lemma equal_iff [NeZero q] (p v : Table q (n+1)) :
    margin v = margin p ↔ ∀ i x, line v i x = line p i x := by
  constructor
  · intro h i x
    rw [← indexed, ← indexed, h]
  · intro h
    funext i y
    have H := h i (i.insertNth (α := fun _ => Fin q) 0 y)
    rwa [← indexed, ← indexed, Fin.removeNth_insertNth] at H

lemma total_zero [NeZero q] {m : Table q (n+1)} (hm : kerZ m) : ∑ x, m x = 0 := by
  have E : margin m = margin 0 := (equal_iff _ _).mpr fun i x => by rw [hm]; simp [line]
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin q) 0) m,
    Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ y, margin m 0 y = 0
  rw [E]; simp [margin]

theorem norm_degree [NeZero q] (m : Table q (n+1)) (hm : kerZ m) :
    norm1 m = 2 * (degree m : ℤ) := by
  have H (x : Cell q (n+1)) : |m x| = 2 * ((m x).toNat : ℤ) - m x := by
    rw [abs_eq_max_neg]; omega
  unfold norm1 degree
  simp only [H, Finset.sum_sub_distrib, total_zero hm, sub_zero, Finset.mul_sum, Nat.cast_sum]

abbrev X (b n : ℕ) := Cell (b+1) n
def binToX (a : Cell b n) : X b n := fun i => (a i).castSucc
def factor (t : Fin (b+1)) (a : Fin b) : ℤ :=
  if t = Fin.last b then -1 else if t = a.castSucc then 1 else 0
def Bmat (n : ℕ) (x : X b n) (a : Cell b n) := ∏ i, factor (x i) (a i)

@[simp] lemma factor_cast (a c : Fin b) :
    factor a.castSucc c = if a = c then 1 else 0 := by simp [factor]
lemma Bmat_bin (a c : Cell b n) :
    Bmat n (binToX a) c = if a = c then 1 else 0 := by
  simp [Bmat,binToX,Finset.prod_boole,← funext_iff]

lemma Bmat_line_zero (i : Fin n) (x : X b n) (a : Cell b n) :
    ∑ t, Bmat n (Function.update x i t) a = 0 := by
  have hfac (c : Fin (b+1)) : Bmat n (Function.update x i c) a =
      factor c (a i) * ∏ j ∈ Finset.univ.erase i, factor (x j) (a j) := by
    unfold Bmat
    rw [← Finset.mul_prod_erase Finset.univ (fun j => factor (Function.update x i c j) (a j))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [hfac,← Finset.sum_mul]
  have h : ∑ t, factor t (a i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [show factor (Fin.last b) (a i) = -1 by simp [factor]]
  rw [h,zero_mul]

lemma kerR_cast_rat {a : Table q n} (ha : kerZ a) : kerR (fun x => (a x : ℚ)) := by
  intro i x
  simpa [line] using congrArg (Int.cast (R := ℚ)) (ha i x)

lemma Bmat_lift_kerR {R : Type*} [CommRing R] (y : Cell b n → R) :
    kerR (fun x => ∑ a : Cell b n, (Bmat n x a : R) * y a) := by
  intro i x
  unfold line
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => by rw [← Finset.sum_mul,← Int.cast_sum,Bmat_line_zero]; simp

lemma kerR_eq_Bmat {R : Type*} [CommRing R] {a : X b n → R} (ha : kerR a) :
    ∀ x : X b n, a x = ∑ c : Cell b n, (Bmat n x c : R) * a (binToX c) := by
  let f (x : X b n) := ∑ c : Cell b n, (Bmat n x c : R) * a (binToX c)
  have hf : kerR f := Bmat_lift_kerR _
  suffices h : ∀ k (x : X b n), (Finset.univ.filter (fun i => x i = Fin.last b)).card = k →
      a x = f x from fun x => h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have ne (i) : x i ≠ Fin.last b := by
      intro hi
      have m : i ∈ Finset.univ.filter (fun j => x j = Fin.last b) := by simp [hi]
      rw [Finset.card_eq_zero.mp hx] at m
      exact Finset.notMem_empty _ m
    let y : Cell b n := fun i => (x i).castPred (ne i)
    have h : x = binToX y := by funext i; exact Fin.ext rfl
    rw [h]; simp [f,Bmat_bin]
  | succ k ih =>
    intro x hx
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter (fun i => x i = Fin.last b)).card by omega)
    have hxi := (Finset.mem_filter.mp hi).2
    have hupd : Function.update x i (Fin.last b) = x := Function.update_eq_self_iff.mpr hxi.symm
    have hh (t : Fin b) : a (Function.update x i t.castSucc) = f (Function.update x i t.castSucc) := by
      apply ih
      have e : Finset.univ.filter (fun j => Function.update x i t.castSucc j = Fin.last b) =
          (Finset.univ.filter (fun j => x j = Fin.last b)).erase i := by
        ext j
        by_cases h : j = i <;> simp [h]
      rw [e, Finset.card_erase_of_mem hi, hx]
      rfl
    have A := ha i x
    have F := hf i x
    unfold line at A F
    rw [Fin.sum_univ_castSucc,hupd] at A F
    simp only [hh] at A
    exact add_left_cancel (A.trans F.symm)

end GammaQ
