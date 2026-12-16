import QBoard
/- Extend the pairwise compatible assignments by zero, following GammaDensePaint. -/
noncomputable section
namespace GammaQ
private def UniqueAt {X : Type} (R : X → ℚ → Prop) := ∀ z a b, R z a → R z b → a = b

private lemma union {X : Type} {R S : X → ℚ → Prop} (r : UniqueAt R) (s : UniqueAt S)
    (dis : ∀ z a b, R z a → S z b → False) : UniqueAt (fun z a => R z a ∨ S z a) := by
  rintro z a b (h|h) (g|g)
  · exact r _ _ _ h g
  · exact (dis _ _ _ h g).elim
  · exact (dis _ _ _ g h).elim
  exact s _ _ _ h g

private lemma paint {X : Type} {R : X → ℚ → Prop} (h : UniqueAt R) :
    ∃ v : X → ℚ, (∀ z a, R z a → v z = a) ∧ ∀ z, v z ≠ 0 → R z (v z) := by
  classical
  let v (z : X) := if e : ∃ a, R z a then e.choose else 0
  refine ⟨v,fun z a ha => ?_,fun z hz => ?_⟩
  · exact (dite_eq_left (show ∃ a, R z a from ⟨a,ha⟩)).trans
      (h _ _ _ (Exists.choose_spec ⟨a,ha⟩) ha)
  unfold v at *
  split <;> rename_i e
  · exact e.choose_spec
  exact (hz (dite_eq_right e)).elim

variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r} {l k : Fin n}

lemma bar_unique (hb : 2 ≤ B) {l' k' : Fin n} {a b g h a' b' g' h'}
    (nx : k.val = l.val+1) (ny : k'.val = l'.val+1)
    (e : (bar U T l k a b g h : Layer B u r d n) = bar U T l' k' a' b' g' h') :
    k = k' ∧ a = a' ∧ b = b' ∧ g = g' ∧ h = h' := by
  have v := height_inj hb k.isLt.le k'.isLt.le (fun i =>
    (bar_height (d := d) U T nx a b g h i).symm.trans
      ((congrArg (fun z => ends z i) e).trans (bar_height U T ny a' b' g' h' i)))
  obtain rfl := Fin.ext v
  obtain rfl : l = l' := Fin.ext (by omega)
  have ne : k ≠ l := by omega
  have E := congrArg (fun z => z.2.2 l) e
  have F := congrArg (fun z => z.2.2 k) e
  simp [bar,ne] at E F
  exact ⟨rfl,E.1,F.1,E.2,F.2⟩

def tailVal (B : ℕ) [NeZero B] (Z : ℚ) (c : Fin B) (j : ℕ) : ℚ :=
  if j = 0 then 1 else if sw B j = c then Z else -Z

structure Layout (U : Q B u) (T : Q B r) (R : Graph B u r d n)
    (A : ∀ l : Fin n, Data B u r d l) (H : ℚ) (v : Layer B u r d n → ℚ) : Prop where
  agree : ∀ l, Agrees v l (R l) (A l)
  bridge : ∀ l k : Fin n, k.val = l.val+1 → ∀ a b g h, Stage U a b g h →
    v (bar U T l k a b g h) = polarity a b g h * level B u r d n H k.val
  tail : ∀ j, j ≤ n → v (plain U T 0 j) = tailVal B (-level B u r d n H n) 0 j
  tip : v (plain U T (sw B n) n) = -level B u r d n H n
  cover : ∀ z, v z ≠ 0 → Occupied U T R z

lemma layout (hb : 2 ≤ B) (hu : U ≠ 0) (hn : 0 < n) (T : Q B r)
    (R : Graph B u r d n) (A : ∀ l : Fin n, Data B u r d l) (H : ℚ) :
    ∃ v, Layout U T R A H v := by
  let L (z : Layer B u r d n) (a : ℚ) :=
    ∃ l x p c i, Good x ∧ Used (R l) x p c i ∧ z = loc x p c i ∧ a = A l x p c i
  let S (z : Layer B u r d n) (m : ℚ) :=
    ∃ l k : Fin n, k.val = l.val+1 ∧ ∃ a b g h, Stage U a b g h ∧ z = bar U T l k a b g h ∧
      m = polarity a b g h * level B u r d n H k.val
  let P (z : Layer B u r d n) (m : ℚ) :=
    ∃ c j, ((c = 0 ∧ j ≤ n) ∨ (c = sw B n ∧ j = n)) ∧ z = plain U T c j ∧
      m = tailVal B (-level B u r d n H n) c j
  have hl : UniqueAt L := by
    rintro z a b ⟨l,x,p,c,i,_,_,rfl,rfl⟩ ⟨k,y,q,t,j,hy,_,e,rfl⟩
    obtain rfl := sameSlot hy e
    obtain ⟨rfl,hh,rfl⟩ := sameSite e
    obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    rfl
  have hs : UniqueAt S := by
    rintro z m w ⟨l,k,nx,a,b,g,h,_,rfl,rfl⟩ ⟨l',k',ny,a',b',g',h',_,e,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := bar_unique hb nx ny e
    rfl
  have hp : UniqueAt P := by
    rintro z a b ⟨c,i,hi,rfl,rfl⟩ ⟨w,j,hj,e,rfl⟩
    have cw : c = w := congrArg Prod.fst e
    have ij : i = j := height_inj hb (by rcases hi with h|h <;> omega)
      (by rcases hj with h|h <;> omega) (fun t : Fin n => congrArg (fun z => ends z t) e)
    rw [cw,ij]
  have sp := union hs hp (by
    rintro _ _ _ ⟨l,k,nx,a,b,g,h,s,rfl,_⟩ ⟨c,j,_,e,_⟩
    obtain ⟨i,hi,_⟩ := Guard.protected (U := U) (T := T)
      (z := (bar U T l k a b g h : Layer B u r d n)) ⟨l,k,nx,a,b,g,h,s,rfl⟩
    rw [e] at hi
    exact hu hi)
  obtain ⟨v,ev,cov⟩ := paint (union hl sp (by
    rintro _ _ _ ⟨l,x,p,c,i,hx,_,rfl,_⟩ (⟨j,k,nx,a,b,g,h,s,e,_⟩|⟨w,j,_,e,_⟩)
    · obtain ⟨t,ht,gt⟩ := Guard.protected (U := U) (T := T) (z := loc x p c i)
        ⟨j,k,nx,a,b,g,h,s,e⟩
      obtain rfl := locOnly hx p c i t ht
      exact digits_ne hb ((locP x p c i).2.1.symm.trans gt)
    have h := (locP x p c i).1
    rw [e] at h
    exact hu h))
  have C (z) (nz : v z ≠ 0) : Occupied U T R z := by
    rcases cov _ nz with ⟨l,x,p,c,i,hx,w,e,_⟩|⟨l,k,nx,a,b,g,h,s,e,_⟩|⟨c,j,t,e,_⟩
    · exact .inl ⟨l,x,p,c,i,hx,w,e⟩
    · exact .inr (.inl ⟨l,k,nx,a,b,g,h,s,e⟩)
    right; right
    rcases t with ⟨rfl,h⟩|⟨rfl,rfl⟩
    · exact .inl ⟨j,h,e⟩
    exact .inr e
  refine ⟨v,fun l => ⟨fun x hx p c i hi => ev _ _ (.inl ⟨l,x,p,c,i,hx,hi,rfl,rfl⟩),
    fun _ _ _ _ hx nz => (C _ nz).active hb hu hx⟩,?_,?_,?_,C⟩
  · exact fun l k nx a b g h s => ev _ _ (.inr (.inl ⟨l,k,nx,a,b,g,h,s,rfl,rfl⟩))
  · exact fun j hj => ev _ _ (.inr (.inr ⟨0,j,.inl ⟨rfl,hj⟩,rfl,rfl⟩))
  exact ev _ _ (.inr (.inr ⟨_,_,.inr ⟨rfl,rfl⟩,rfl,by simp [tailVal,hn.ne']⟩))

#print axioms layout
end GammaQ
