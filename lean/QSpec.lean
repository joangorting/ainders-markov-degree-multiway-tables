import QCircuit
/- The full minor maximum, finite move sets, and the least degree cap.
   The path argument is adapted from Bridge79 (see FIBERCERT_LICENSE). -/
namespace GammaQ
open Finset
variable {b n q : ℕ}

noncomputable def Delta (b n : ℕ) : ℕ :=
  univ.sup fun p : (Fin (b^n) ≃ Cell b n) × (Fin (b^n) → X b n) =>
    (Matrix.of fun i j => Bmat n (p.2 i) (p.1 j)).det.natAbs

lemma minor_max (b n : ℕ) : MinorCap b n (Delta b n) := by
  intro d e x
  have hd : d = b^n := by simpa [Cell] using Fintype.card_congr e
  subst d
  rw [← Int.natCast_natAbs,Int.ofNat_le]
  exact le_sup (f := fun p : (Fin (b^n) ≃ Cell b n) × (Fin (b^n) → X b n) =>
    (Matrix.of fun i j => Bmat n (p.2 i) (p.1 j)).det.natAbs) (mem_univ (e,x))

lemma restrict_zero {M N : Set (Table q n)} (hM : connects M)
    (h : ∀ m ∈ M, m ≠ 0 → m ∈ N) : connects N := by
  intro p v hp hv
  have hw := hM p v hp hv
  clear hv
  induction hw with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases xy : x = y
    · exact xy ▸ ih
    exact ih.tail ⟨e.1,e.2.1,e.2.2.imp
      (fun a => h _ a (sub_ne_zero.mpr (Ne.symm xy))) (fun a => h _ a (sub_ne_zero.mpr xy))⟩

lemma collect [NeZero q] {M : Set (Table q (n+1))} {B : ℕ} (hM : connects M)
    (bound : ∀ m ∈ M, kerZ m ∧ degree m ≤ B) : admits q (n+1) B := by
  classical
  let S := {m : Table q (n+1) | m ∈ M ∧ m ≠ 0}
  let C := 2 * (B : ℤ)
  have f : S.Finite := by
    refine (Set.Finite.pi (fun _ : Cell q (n+1) => Set.finite_Icc (-C) C)).subset ?_
    intro m hm x _
    obtain ⟨hk,hd⟩ := bound m hm.1
    have le : |m x| ≤ norm1 m := Finset.single_le_sum (f := fun y => |m y|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    rw [norm_degree _ hk] at le
    apply abs_le.mp
    unfold C
    omega
  refine ⟨f.toFinset, ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    have h := f.mem_toFinset.mp hm
    exact ⟨h.2, (bound m h.1).1⟩
  · exact restrict_zero hM fun m h ne => f.mem_toFinset.mpr ⟨h,ne⟩
  · exact fun m hm => (bound m (f.mem_toFinset.mp hm).1).2

theorem finite_cap (b n : ℕ) [NeZero b] :
    admits (b+1) (n+1) (b^(n+1) * (b+1)^(n+1) * Delta b (n+1) / 2) := by
  apply collect (connects_of_minorCap (minor_max b (n+1)))
  rintro m ⟨hk,hle⟩
  refine ⟨hk,?_⟩
  rw [norm_degree m hk] at hle
  have H : 2 * degree m ≤ b^(n+1) * (((b+1)^(n+1) - (b^(n+1)-1)) * Delta b (n+1)) := by
    exact_mod_cast hle
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_comm (degree m),mul_assoc]
  exact H.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le ..)))

private lemma nullary (q : ℕ) : admits q 0 1 := by
  classical
  let u : Table q 0 := fun _ => 1
  let M := ({u} : Finset (Table q 0))
  refine ⟨M,⟨?_,?_⟩,?_⟩
  · simp only [M,mem_singleton,forall_eq]
    exact ⟨fun h => one_ne_zero (congrFun h Fin.elim0),fun i => Fin.elim0 i⟩
  · intro p v hp hv
    let x : Cell q 0 := Fin.elim0
    let R (a c : Table q 0) := fiber p a ∧ fiber p c ∧
      (c-a ∈ (M : Set (Table q 0)) ∨ a-c ∈ (M : Set (Table q 0)))
    let f (i : ℕ) : Table q 0 := fun _ => i
    have ft (i) : fiber p (f i) := ⟨fun _ => Int.natCast_nonneg _,fun j => Fin.elim0 j⟩
    have reach (a c : ℕ) (h : a ≤ c) :
        Relation.ReflTransGen R (f a) (f c) ∧ Relation.ReflTransGen R (f c) (f a) := by
      induction c,h using Nat.le_induction with
      | base => exact ⟨.refl,.refl⟩
      | succ c _ ih =>
        have mem : f (c+1) - f c ∈ (M : Set (Table q 0)) := by
          change f (c+1) - f c ∈ M
          simp [M,funext_iff,f,u]
        exact ⟨ih.1.tail ⟨ft _,ft _,.inl mem⟩,ih.2.head ⟨ft _,ft _,.inr mem⟩⟩
    have eq (z : Table q 0) (hz : fiber p z) : f (z x).toNat = z := by
      funext y
      rw [Subsingleton.elim y x]
      exact Int.toNat_of_nonneg (hz.1 x)
    change Relation.ReflTransGen R p v
    conv_lhs => rw [← eq _ hp]
    conv_rhs => rw [← eq _ hv]
    exact (le_total _ _).elim (fun h => (reach _ _ h).1) (fun h => (reach _ _ h).2)
  · simp [M,degree,u]

theorem exists_deg_cap (q n : ℕ) : ∃ B, admits q n B := by
  classical
  cases n with
  | zero => exact ⟨_,nullary q⟩
  | succ n =>
    by_cases h : 2 ≤ q
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' h
      exact ⟨_,finite_cap (b+1) n⟩
    refine ⟨0,∅,⟨by simp,?_⟩,by simp⟩
    intro p v _ hv
    have eq : v = p := by
      funext x
      have : Unique (Fin q) := ⟨⟨x 0⟩,fun i => Fin.ext (by omega)⟩
      have h' := hv.2 0 x
      simpa only [line,Fintype.sum_unique,show (default : Fin q) = x 0 from Subsingleton.elim _ _,
        Function.update_eq_self] using h'
    subst v
    exact .refl

open scoped Classical in
noncomputable def minDegCap (q n : ℕ) := Nat.find (exists_deg_cap q n)

theorem reference (q n B : ℕ) : minDegCap q n ≤ B ↔ admits q n B := by
  classical
  refine ⟨fun h => ?_, Nat.find_min' (exists_deg_cap q n)⟩
  obtain ⟨M,hm,bd⟩ := Nat.find_spec (exists_deg_cap q n)
  exact ⟨M,hm,fun m e => (bd _ e).trans h⟩

#print axioms exists_deg_cap
#print axioms reference

/-- The nonredundant indexing deletes the varying coordinate. -/
theorem line_count (q n : ℕ) :
    Fintype.card (Fin (n+1) × Cell q n) = (n+1)*q^n := by simp [Cell]

abbrev Totals (q n : ℕ) := Fin (n+1) → Cell q n → ℤ
def member (b : Totals q n) (p : Table q (n+1)) :=
  (∀ x, 0 ≤ p x) ∧ margin p = b
def joins (M : Finset (Table q (n+1))) : Prop :=
  ∀ (b : Totals q n) (p y : Table q (n+1)), member b p → member b y →
    ∃ ms : List (Table q (n+1)), (∀ u ∈ ms, u ∈ M ∨ -u ∈ M) ∧
      p + ms.sum = y ∧ ∀ j ≤ ms.length, member b (p + (ms.take j).sum)

lemma member_iff [NeZero q] (p y : Table q (n+1)) : member (margin p) y ↔ fiber p y :=
  and_congr_right' (equal_iff p y)

/-- Equivalence of path encodings, for any finite move set, even before imposing
    kernel membership or excluding the zero increment. -/
theorem path_iff [NeZero q] (M : Finset (Table q (n+1))) : connects (M : Set (Table q (n+1))) ↔ joins M := by
  classical
  constructor
  · intro conn b p y hp hq
    have bp := hp.2
    subst b
    have walk := conn p y ((member_iff _ _).mp hp) ((member_iff _ _).mp hq)
    clear hq
    induction walk with
    | refl => exact ⟨[], by simp, by simp, by simpa using hp⟩
    | @tail x y _ edge ih =>
      obtain ⟨L,hL,hx,hpre⟩ := ih
      have hy : p + (L ++ [y-x]).sum = y := by
        rw [List.sum_append, List.sum_singleton, ← add_assoc, hx]
        abel
      refine ⟨L ++ [y-x], ?_, hy, ?_⟩
      · intro u hu
        rcases List.mem_append.mp hu with left|right
        · exact hL _ left
        · obtain rfl := List.mem_singleton.mp right
          rw [neg_sub]
          exact edge.2.2
      · intro j hj
        by_cases e : j ≤ L.length
        · rw [List.take_append_of_le_length e]
          exact hpre j e
        · have e' : (L ++ [y-x]).length ≤ j := by simp; omega
          rw [List.take_of_length_le e', hy]
          exact (member_iff _ _).mpr edge.2.1
  · intro join p y hp hq
    obtain ⟨L,step,last,pre⟩ := join _ p y ((member_iff _ _).mpr hp) ((member_iff _ _).mpr hq)
    let f (i : ℕ) := p + (L.take i).sum
    let R (x y : Table q (n+1)) := fiber p x ∧ fiber p y ∧
      (y - x ∈ (M : Set (Table q (n+1))) ∨ x - y ∈ (M : Set (Table q (n+1))))
    have path (i : ℕ) (hi : i ≤ L.length) : Relation.ReflTransGen R p (f i) := by
      induction i with
      | zero => simp [f]; exact .refl
      | succ i ih =>
        have hs : i < L.length := hi
        have delta : f (i+1) - f i = L[i] := by
          unfold f
          rw [List.take_succ_eq_append_getElem hs, List.sum_append, List.sum_singleton]
          abel
        refine (ih hs.le).tail ⟨(member_iff _ _).mp (pre _ hs.le),
          (member_iff _ _).mp (pre _ hi), ?_⟩
        rw [← neg_sub (f (i+1)) (f i), delta]
        exact step _ (List.getElem_mem hs)
    have hlast : f L.length = y := by simpa [f] using last
    exact hlast ▸ path L.length le_rfl

theorem basis_iff [NeZero q] (M : Finset (Table q (n+1))) :
    basis M ↔ (∀ z ∈ M, z ≠ 0 ∧ margin z = 0) ∧ joins M := by
  have E (z : Table q (n+1)) : kerZ z ↔ margin z = 0 := by
    have e : margin (0 : Table q (n+1)) = 0 := by ext; simp [margin]
    rw [← e,equal_iff]
    simp [kerZ,kerR,line]
  simp only [basis,path_iff,E]

#print axioms basis_iff
end GammaQ
