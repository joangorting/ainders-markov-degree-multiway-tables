import QPath
/- Orient the path. Each internal context has one arrival and one departure. -/
noncomputable section
namespace GammaQ
open Set
variable {B : ℕ} {X : Type} [Box X B] {s : Set X} {a b : X} {n : ℕ}

structure Run (s : Set X) (a b : X) (n : ℕ) (H : ℚ) (R : X → X → Prop) (f : X → ℚ) : Prop where
  start : f a = 1
  finish : H * f b = H^n
  link : ∀ {x y}, R x y → x ∈ s ∧ y ∈ s ∧ x ≠ b ∧ y ≠ a ∧ Edge x y ∧ x ≠ y ∧ H*f x = f y
  out : ∀ {x y z}, R x y → R x z → y = z
  inc : ∀ {x y z}, R y x → R z x → y = z
  reach : ∀ P : X → Prop, P a → (∀ x y, R x y → P x → P y) → ∀ x ∈ s, P x

lemma Trail.run (h : Trail s a b n) (H : ℚ) : ∃ R f, Run s a b n H R f := by
  classical
  induction h with
  | one a =>
    exact ⟨fun _ _ => False,fun _ => 1,rfl,by simp,by simp,by simp,by simp,
      fun P e _ x hx => (mem_singleton_iff.mp hx).symm ▸ e⟩
  | @join s t a b u z n m L T dis e l r =>
    obtain ⟨R,f,l⟩ := l
    obtain ⟨S,g,r⟩ := r
    let F x := if x ∈ s then f x else H^n * g x
    let D x y := R x y ∨ S x y ∨ (x = b ∧ y = u)
    have fs (x) (hx : x ∈ s) : F x = f x := ite_eq_left hx
    have ft (x) (hx : x ∈ t) : F x = H^n * g x := ite_eq_right (disjoint_right.mp dis hx)
    have bs := L.ends.2.1
    have ut := T.ends.1
    have nz {x y} (hx : x ∈ s) (hy : y ∈ t) : x ≠ y := by
      rintro rfl; exact disjoint_left.mp dis hx hy
    refine ⟨D,F,(fs _ L.ends.1).trans l.start,?_,?_,?_,?_,?_⟩
    · rw [ft _ T.ends.2.1,mul_left_comm,r.finish,pow_add]
    · rintro x y (h|h|⟨rfl,rfl⟩)
      · obtain ⟨hx,hy,_,ne,E,q,k⟩ := l.link h
        exact ⟨.inl hx,.inl hy,nz hx T.ends.2.1,ne,E,q,by rw [fs _ hx,fs _ hy,k]⟩
      · obtain ⟨hx,hy,ne,_,E,q,k⟩ := r.link h
        exact ⟨.inr hx,.inr hy,ne,(nz L.ends.1 hy).symm,E,q,by rw [ft _ hx,ft _ hy,mul_left_comm,k]⟩
      exact ⟨.inl bs,.inr ut,nz bs T.ends.2.1,(nz L.ends.1 ut).symm,e,nz bs ut,
        by rw [fs _ bs,ft _ ut,l.finish,r.start,mul_one]⟩
    · rintro x y w (h|h|⟨rfl,rfl⟩) (k|k|⟨hk,kw⟩)
      · exact l.out h k
      · exact (nz (l.link h).1 (r.link k).1 rfl).elim
      · exact ((l.link h).2.2.1 hk).elim
      · exact (nz (l.link k).1 (r.link h).1 rfl).elim
      · exact r.out h k
      · exact (nz bs (r.link h).1 hk.symm).elim
      · exact ((l.link k).2.2.1 rfl).elim
      · exact (nz bs (r.link k).1 rfl).elim
      exact kw.symm
    · rintro x y w (h|h|⟨rfl,rfl⟩) (k|k|⟨hk,kw⟩)
      · exact l.inc h k
      · exact (nz (l.link h).2.1 (r.link k).2.1 rfl).elim
      · exact (nz (l.link h).2.1 ut kw).elim
      · exact (nz (l.link k).2.1 (r.link h).2.1 rfl).elim
      · exact r.inc h k
      · exact ((r.link h).2.2.2.1 kw).elim
      · exact (nz (l.link k).2.1 ut rfl).elim
      · exact ((r.link k).2.2.2.1 rfl).elim
      exact hk.symm
    intro P pa step
    have left := l.reach P pa fun x y h => step x y (.inl h)
    have pu := step b u (.inr (.inr ⟨rfl,rfl⟩)) (left _ bs)
    have right := r.reach P pu fun x y h => step x y (.inr (.inl h))
    exact fun x hx => Or.elim hx (left x) (right x)

variable [Fintype X] {p : Fin B → X} {v w : X → ℚ}

/-- Isolation is stated on the physical line, including all unused digits. -/
def Clear (v : X → ℚ) (p : Fin B → X) (i j : Fin B) :=
  ∀ t, v (p t) ≠ 0 → t = i ∨ t = j

lemma pass_keeps (hw : Keeps v w) (h : Axis p) {i j : Fin B} (c : Clear v p i j)
    (e : i ≠ j → v (p i) + v (p j) = 0) (z : w (p i) = 0) : w (p j) = 0 := by
  by_cases ne : i = j
  · exact ne ▸ z
  have E (u : X → ℚ) (hu : ∀ x, v x = 0 → u x = 0) :
      ∑ t, u (p t) = u (p i) + u (p j) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin B))) (by
      intro t _ ht
      apply hu
      by_contra hn
      exact ht (by simpa using c _ hn)),Finset.sum_pair ne]
  have H := h.keeps hw i ((E v (fun _ => id)).trans (e ne))
  rwa [E w hw.zero,z,zero_add] at H

/-- A wire visits exactly two distinct nonzero entries on a full axis. -/
def WirePair (v : X → ℚ) (x y : X) :=
  ∃ (p : Fin B → X) (i j : Fin B), Axis p ∧ i ≠ j ∧ x = p i ∧ y = p j ∧
    (∀ t, v (p t) ≠ 0 ↔ t = i ∨ t = j) ∧ v x + v y = 0

def Follows (v w : X → ℚ) :=
  ∀ (p : Fin B → X) i j, Axis p → i ≠ j → Clear v p i j →
    v (p i) + v (p j) = 0 → w (p i) = 0 → w (p j) = 0

lemma Keeps.follows (hw : Keeps v w) : Follows v w :=
  fun _ _ _ a _ c e => pass_keeps hw a c (fun _ => e)

omit [Fintype X] in
lemma pass (hw : Follows v w) (h : Axis p) {i j : Fin B} (c : Clear v p i j)
    (e : i ≠ j → v (p i) + v (p j) = 0) (z : w (p i) = 0) : w (p j) = 0 := by
  by_cases ne : i = j
  · exact ne ▸ z
  exact hw p i j h ne c (e ne) z

omit [Fintype X] in
lemma Clear.exact_pair {i j : Fin B} (c : Clear v p i j) (h : Axis p) (ne : i ≠ j)
    (e : v (p i) + v (p j) = 0) (nz : v (p i) ≠ 0) : WirePair v (p i) (p j) := by
  refine ⟨p,i,j,h,ne,rfl,rfl,fun t => ⟨c t,?_⟩,e⟩
  rintro (rfl|rfl)
  · exact nz
  intro z
  rw [z,add_zero] at e
  exact nz e

omit [Fintype X] in
lemma Axis.fillSlot {n : ℕ} {l : Fin n} {f : Fin B → X} (h : Axis f)
    (c : Bulk.Ctx l X) : Axis (fun t => fill l (f t) c) := splitAxis l (h.left c)

end GammaQ
