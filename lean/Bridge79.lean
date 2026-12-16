import Spec79
import UpperBound75

namespace Bridge79
open Fiber75 Spec79
variable {n : ℕ}

lemma indexed (a : Table (n+1)) (i : Fin (n+1)) (x : Cell (n+1)) :
    margin a i (i.removeNth x) = line a i x := by
  simp [margin, Fin.sum_univ_succ, line, add_assoc]

lemma equal_iff (p q : Table (n+1)) :
    margin q = margin p ↔ ∀ i x, line q i x = line p i x := by
  constructor
  · intro h i x
    rw [← indexed, ← indexed, h]
  · intro h
    funext i y
    have H := h i (i.insertNth (α := fun _ => Fin 3) 0 y)
    rwa [← indexed, ← indexed, Fin.removeNth_insertNth] at H

lemma member_iff (p q : Table (n+1)) : member (margin p) q ↔ fiber p q :=
  and_congr_right' (equal_iff p q)

lemma margin_iff (m : Table (n+1)) : margin m = 0 ↔ ker m := by
  have E : margin (0 : Table (n+1)) = 0 := by ext; simp [margin]
  rw [← E, equal_iff]
  simp [ker, line]

lemma total_zero {m : Table (n+1)} (hm : margin m = 0) : ∑ x, m x = 0 := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => Fin 3) 0) m,
    Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ y, margin m 0 y = 0
  simp [hm]

theorem norm_degree (m : Table (n+1)) (hm : margin m = 0) :
    norm1 m = 2 * (degree m : ℤ) := by
  have H (x : Cell (n+1)) : |m x| = 2 * ((m x).toNat : ℤ) - m x := by
    rw [abs_eq_max_neg]; omega
  unfold norm1 degree
  simp only [H, Finset.sum_sub_distrib, total_zero hm, sub_zero, Finset.mul_sum,
    Nat.cast_sum]

/-- Equivalence of path encodings, for any finite move set, even before imposing
    kernel membership or excluding the zero increment. -/
theorem path_iff (M : Finset (Table (n+1))) : connects (M : Set (Tab (n+1))) ↔ joins M := by
  classical
  constructor
  · intro conn b p q hp hq
    have bp := hp.2
    subst b
    have walk := conn p q ((member_iff _ _).mp hp) ((member_iff _ _).mp hq)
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
  · intro join p q hp hq
    obtain ⟨L,step,last,pre⟩ := join _ p q ((member_iff _ _).mpr hp) ((member_iff _ _).mpr hq)
    let f (i : ℕ) := p + (L.take i).sum
    let R (x y : Tab (n+1)) := fiber p x ∧ fiber p y ∧
      (y - x ∈ (M : Set (Tab (n+1))) ∨ x - y ∈ (M : Set (Tab (n+1))))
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
    have hlast : f L.length = q := by simpa [f] using last
    exact hlast ▸ path L.length le_rfl

lemma restrict_zero {M N : Set (Tab n)} (hM : connects M)
    (h : ∀ m ∈ M, m ≠ 0 → m ∈ N) : connects N := by
  intro p q hp hq
  have hw := hM p q hp hq
  clear hq
  induction hw with
  | refl => exact .refl
  | @tail x y _ e ih =>
    by_cases xy : x = y
    · exact xy ▸ ih
    exact ih.tail ⟨e.1,e.2.1,e.2.2.imp
      (fun a => h _ a (sub_ne_zero.mpr (Ne.symm xy))) (fun a => h _ a (sub_ne_zero.mpr xy))⟩

lemma collect {M : Set (Table (n+1))} {B : ℕ} (hM : connects M)
    (bound : ∀ m ∈ M, ker m ∧ degree m ≤ B) : admits n B := by
  classical
  let S := {m : Table (n+1) | m ∈ M ∧ m ≠ 0}
  let C := 2 * (B : ℤ)
  have f : S.Finite := by
    refine (Set.Finite.pi (fun _ : Cell (n+1) => Set.finite_Icc (-C) C)).subset ?_
    intro m hm x _
    obtain ⟨hk,hd⟩ := bound m hm.1
    have le : |m x| ≤ norm1 m := Finset.single_le_sum (f := fun y => |m y|)
      (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    rw [norm_degree _ ((margin_iff _).mpr hk)] at le
    apply abs_le.mp
    unfold C
    omega
  refine ⟨f.toFinset, ⟨?_, (path_iff _).mp ?_⟩, ?_⟩
  · intro m hm
    have h := f.mem_toFinset.mp hm
    exact ⟨h.2, (margin_iff _).mpr (bound m h.1).1⟩
  · exact restrict_zero hM fun m h ne => f.mem_toFinset.mpr ⟨h,ne⟩
  · exact fun m hm => (bound m (f.mem_toFinset.mp hm).1).2

/-- All positive dimensions and every proposed cap, including zero. -/
theorem reference : Reference minDegCap := by
  classical
  intro k B
  constructor
  · intro h
    have c : connects {m : Tab (k+1) | ker m ∧ norm1 m ≤ 2 * (minDegCap (k+1) : ℤ)} :=
      Nat.find_spec (exists_deg_cap (k+1))
    apply collect c
    rintro m ⟨hk,hle⟩
    rw [norm_degree _ ((margin_iff _).mpr hk)] at hle
    exact ⟨hk,by omega⟩
  · rintro ⟨M,⟨kernel,joined⟩,bound⟩
    apply Nat.find_min' (exists_deg_cap (k+1))
    apply restrict_zero ((path_iff M).mpr joined)
    intro m hm _
    have hk := (kernel m hm).2
    have h := bound m hm
    refine ⟨(margin_iff _).mp hk,?_⟩
    rw [norm_degree _ hk]
    omega

#print axioms indexed
#print axioms equal_iff
#print axioms member_iff
#print axioms margin_iff
#print axioms total_zero
#print axioms norm_degree
#print axioms path_iff
#print axioms restrict_zero
#print axioms collect
#print axioms reference
/- Vendored from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/

end Bridge79
