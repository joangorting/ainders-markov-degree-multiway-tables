import QAxis
/- Reflected products as disjoint concatenation trees (GammaDensePath). -/
noncomputable section
namespace GammaQ
open Set
variable {B : ℕ} {X Y : Type} [Box X B] [Box Y B]

inductive Trail : Set X → X → X → ℕ → Prop
  | one (a : X) : Trail {a} a a 1
  | join {s t a b c d n m} : Trail s a b n → Trail t c d m →
    Disjoint s t → Edge b c → Trail (s ∪ t) a d (n+m)

variable {s : Set X} {t : Set Y} {a b : X} {c d : Y} {n m : ℕ}

lemma Trail.ends (h : Trail s a b n) : a ∈ s ∧ b ∈ s ∧ 0 < n := by
  induction h with
  | one => simp
  | join _ _ _ _ l r => exact ⟨Or.inl l.1,Or.inr r.2.1, Nat.add_pos_left l.2.2 _⟩

lemma Trail.rev (h : Trail s a b n) : Trail s b a n := by
  induction h with
  | one => exact .one _
  | join _ _ dis e l r => rw [union_comm,add_comm]; exact r.join l dis.symm e.symm

lemma Trail.map (h : Trail s a b n) (f : X → Y) (inj : Function.Injective f)
    (step : ∀ x y, Edge x y → Edge (f x) (f y)) :
    Trail (f '' s) (f a) (f b) n := by
  induction h with
  | one => rw [image_singleton]; exact .one _
  | join _ _ dis e l r =>
    rw [image_union]
    exact l.join r (by
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
      exact disjoint_left.mp dis hx (inj eq ▸ hy)) (step _ _ e)

lemma Trail.product (h : Trail s a b n) (k : Trail t c d m) :
    ∃ z, Trail (s ×ˢ t) (a,c) (b,z) (n*m) ∧ (z = c ∨ z = d) := by
  induction h generalizing c d with
  | one x =>
    refine ⟨d,?_,Or.inr rfl⟩
    rw [one_mul]
    have eq : {x} ×ˢ t = Prod.mk x '' t := by ext ⟨u,v⟩; simp [eq_comm,and_comm]
    rw [eq]
    exact k.map _ (fun _ _ h => congrArg Prod.snd h) (fun _ _ e => e.right x)
  | @join s u a b x y n p _ _ dis e l r =>
    obtain ⟨z,hz,hz'⟩ := l k
    rw [add_mul,Set.union_prod]
    have dis' : Disjoint (s ×ˢ t) (u ×ˢ t) :=
      disjoint_left.mpr fun _ h1 h2 => disjoint_left.mp dis h1.1 h2.1
    rcases hz' with rfl|rfl
    · obtain ⟨w,hw,q⟩ := r k
      exact ⟨w,hz.join hw dis' (e.left _),q⟩
    obtain ⟨w,hw,q⟩ := r k.rev
    exact ⟨w,hz.join hw dis' (e.left _),q.symm⟩

lemma Trail.trim (h : Trail s a b n) :
    (s = {a} ∧ a = b ∧ n = 1) ∨ ∃ x, Edge a x ∧ Trail (s \ {a}) x b (n-1) := by
  induction h with
  | one => exact .inl ⟨rfl,rfl,rfl⟩
  | @join s t a b c d n m L R dis e l _ =>
    right
    have ha := disjoint_left.mp dis L.ends.1
    rcases l with ⟨rfl,rfl,rfl⟩|⟨x,hx,T⟩
    · refine ⟨c,e,?_⟩
      rw [show ({a} ∪ t) \ {a} = t by ext; simp; grind,show 1+m-1=m by omega]
      exact R
    refine ⟨x,hx,?_⟩
    have := L.ends.2.2
    rw [show (s ∪ t) \ {a} = (s \ {a}) ∪ t by ext; simp; grind,show n+m-1=n-1+m by omega]
    exact T.join R (dis.mono_left sdiff_subset) e

lemma multi {L : Type} [Fintype L] [DecidableEq L] (x : L → X)
    (h : ∀ i, ∃ z, Trail s (x i) z n) :
    ∃ z, Trail {y : L → X | ∀ i, y i ∈ s} x z (n ^ Fintype.card L) := by
  suffices H : ∀ k (J : Type) [Fintype J] [DecidableEq J], Fintype.card J = k →
      ∀ a : J → X, (∀ i, ∃ z, Trail s (a i) z n) →
      ∃ z, Trail {y : J → X | ∀ i, y i ∈ s} a z (n ^ k) from H _ _ rfl x h
  intro k
  induction k with
  | zero =>
    intro J fi de card a _
    have empty := Fintype.card_eq_zero_iff.mp card
    have e : {y : J → X | ∀ i, y i ∈ s} = {a} := by
      ext y
      exact iff_of_true (fun i => isEmptyElim i) (Subsingleton.elim y a)
    rw [e,pow_zero]
    exact ⟨a,.one _⟩
  | succ k ih =>
    intro J fi de card a ha
    obtain ⟨l⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
    let K := {i : J // i ≠ l}
    let E := Equiv.funSplitAt l X
    have ck : Fintype.card K = k := by
      unfold K
      rw [Fintype.card_subtype_compl (· = l),Fintype.card_subtype_eq,card]; omega
    obtain ⟨b,hb⟩ := ha l
    obtain ⟨c,hc⟩ := ih K ck (fun i => a i) fun i => ha i
    obtain ⟨d,hd,_⟩ := hb.product hc
    have em (u : X × (K → X)) : E.symm u l = u.1 := congrArg Prod.fst (E.apply_symm_apply u)
    have eo (u : X × (K → X)) (i : J) (hi : i ≠ l) : E.symm u i = u.2 ⟨i,hi⟩ :=
      congrFun (congrArg Prod.snd (E.apply_symm_apply u)) ⟨i,hi⟩
    have step (u v : X × (K → X)) (e : Edge u v) : Edge (E.symm u) (E.symm v) := by
      obtain ⟨p,i,j,h,rfl,rfl⟩ := e
      exact ⟨_,i,j,splitAxis l h,rfl,rfl⟩
    have M := hd.map E.symm E.symm.injective step
    have seteq : E.symm '' (s ×ˢ {y : K → X | ∀ i, y i ∈ s}) = {y | ∀ i, y i ∈ s} := by
      ext y
      constructor
      · rintro ⟨u,hu,rfl⟩ i
        by_cases hi : i = l
        · rw [hi,em]; exact hu.1
        rw [eo _ i hi]; exact hu.2 _
      exact fun hy => ⟨E y,⟨hy _,fun _ => hy _⟩,E.symm_apply_apply _⟩
    rw [seteq,show (a l,fun i : K => a i) = E a from rfl,E.symm_apply_apply,← pow_succ'] at M
    exact ⟨_,M⟩


lemma digits (s : Finset (Fin B)) (a : Fin B) (ha : a ∈ s) :
    ∃ b, Trail (↑s : Set (Fin B)) a b s.card := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : (s.erase a).Nonempty
    · obtain ⟨c,hc⟩ := h
      obtain ⟨b,t⟩ := ih _ (Finset.erase_ssubset ha) _ hc
      have e : (↑s : Set (Fin B)) = {a} ∪ ↑(s.erase a) := by ext x; simp; grind
      have n := Finset.card_pos.mpr (show s.Nonempty from ⟨a,ha⟩)
      rw [e,show s.card = 1 + (s.erase a).card by rw [Finset.card_erase_of_mem ha]; omega]
      exact ⟨b,(Trail.one a).join t (by simp) (bitEdge _ _)⟩
    have e : s = {a} := by
      rw [← Finset.insert_erase ha,Finset.not_nonempty_iff_eq_empty.mp h]
      rfl
    subst s
    exact ⟨a,by simpa using Trail.one a⟩

lemma digitFull (a : Fin B) : ∃ z, Trail univ a z B := by
  simpa using digits Finset.univ a (Finset.mem_univ _)

lemma full {L : Type} [Fintype L] [DecidableEq L] (a : Cube B L) :
    ∃ z, Trail univ a z (B^Fintype.card L) := by
  simpa using multi a (fun i => digitFull (a i))

variable [NeZero B]
lemma nonzero (hB : 2 ≤ B) (r : ℕ) (hr : 0 < r) :
    ∃ a b : Q B r, Edge 0 a ∧ Trail {x | x ≠ 0} a b (B^r-1) := by
  obtain ⟨b,hb⟩ := full (0 : Q B r)
  rw [Fintype.card_fin] at hb
  rcases hb.trim with ⟨_,_,eq⟩|⟨a,e,t⟩
  · have := one_lt_pow₀ (show 1 < B from hB) hr.ne'
    omega
  exact ⟨a,b,e,by rw [show {x : Q B r | x ≠ 0} = univ \ {0} by ext; simp]; exact t⟩

omit [NeZero B] in
lemma Edge.swap {x y : X × Y} (e : Edge x y) : Edge x.swap y.swap := by
  obtain ⟨p,a,b,⟨i,h,c⟩,rfl,rfl⟩ := e
  refine ⟨fun t => (p t).swap,a,b,?_,rfl,rfl⟩
  cases i with
  | inl i =>
    refine ⟨.inr i,h,?_⟩
    rintro (j|j) hj
    · exact c (.inr j) (by simp)
    exact c (.inl j) (fun e => hj (congrArg Sum.inr (Sum.inl.inj e)))
  | inr i =>
    refine ⟨.inl i,h,?_⟩
    rintro (j|j) hj
    · exact c (.inr j) (fun e => hj (congrArg Sum.inl (Sum.inr.inj e)))
    exact c (.inl j) (by simp)

lemma Trail.switched (hB : 2 ≤ B) (h : Trail s a b n) :
    Trail ((univ : Set (Fin B)) ×ˢ s) (0,a) (1,a) (B*n) := by
  let S := (Finset.univ : Finset (Fin B)).erase 0
  obtain ⟨c,k⟩ := digits S 1 (by simp [S,(digits_ne hB).symm])
  obtain ⟨z,t,_⟩ := h.product k
  have P := (t.map Prod.swap Prod.swap_injective (fun _ _ e => e.swap)).rev
  have L := h.map (Prod.mk (0 : Fin B)) (fun _ _ e => congrArg Prod.snd e)
    (fun _ _ e => e.right _)
  have he : (univ : Set (Fin B)) ×ˢ s =
      Prod.mk 0 '' s ∪ Prod.swap '' (s ×ˢ (S : Set (Fin B))) := by
    ext ⟨i,x⟩
    simp [S]
    grind
  have le : B*n = n + n*S.card := by
    have sc : S.card = B-1 := by simp [S]
    rw [sc,add_comm,← Nat.mul_succ, show (B-1).succ = B by omega,mul_comm]
  rw [he,le]
  apply L.join P _ ((bitEdge 0 z).left _)
  rw [disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨⟨y,i⟩,hy,e⟩
  exact (Finset.mem_erase.mp hy.2).1 (congrArg Prod.fst e)

def sw (B : ℕ) [NeZero B] (j : ℕ) : Fin B := if j%2 = 0 then 0 else 1

lemma Trail.switch (hB : 2 ≤ B) (h : Trail s a b n) (j : ℕ) :
    Trail ((univ : Set (Fin B)) ×ˢ s) (sw B j,a) (sw B (j+1),a) (B*n) := by
  by_cases e : j%2 = 0
  · simpa [sw,e,show (j+1)%2 ≠ 0 by omega] using h.switched hB
  simpa [sw,e,show (j+1)%2 = 0 by omega] using (h.switched hB).rev

open Bulk
variable {u r d : ℕ}
def mult (B u r d n : ℕ) := (B^r-1) * B^(d+1) * ((B^u-1)*B^(r+6))^(n-1)
def ordinary (U : Q B u) (T : Q B r) (b : Fin B) : Letter B u r := (U,T,0,b)
def pattern (U : Q B u) (T : Q B r) (j : ℕ) : Fin n → Letter B u r :=
  fun i => ordinary U T (if i.val < j then 1 else 0)
def corner (U : Q B u) (T : Q B r) (l : Fin n) (j : ℕ) : Site B u r d l :=
  (sw B j,0,T,drop (pattern U T l.val) l)

lemma slotPath (hB : 2 ≤ B) (U : Q B u) (T : Q B r) {U' T'}
    (hu : Trail {x | x ≠ 0} U U' (B^u-1))
    (ht : Trail {x | x ≠ 0} T T' (B^r-1)) (l : Fin n) :
    Trail {x : Site B u r d l | Good x} (corner U T l l.val)
      (corner U T l (l.val+1)) (mult B u r d n) := by
  have ord (b) : ∃ z, Trail {x : Letter B u r | x.1 ≠ 0} (ordinary U T b) z ((B^u-1)*B^(r+6)) := by
    obtain ⟨_,P⟩ := digitFull b
    obtain ⟨_,S⟩ := digitFull (0 : Fin B)
    obtain ⟨_,G,_⟩ := S.product S
    obtain ⟨_,D,_⟩ := G.product S
    obtain ⟨_,E,_⟩ := G.product D
    obtain ⟨_,K,_⟩ := E.product P
    obtain ⟨_,V⟩ := full T
    obtain ⟨_,Y,_⟩ := V.product K
    obtain ⟨_,Z,_⟩ := hu.product Y
    rw [Fintype.card_fin,show B^r * (B*B*(B*B*B)*B) = B^(r+6) by ring] at Z
    simp only [Set.univ_prod_univ] at Z
    exact ⟨_,by rw [show {x : Letter B u r | x.1 ≠ 0} =
      {x | x ≠ 0} ×ˢ Set.univ by ext; simp]; exact Z⟩
  obtain ⟨_,P⟩ := multi (s := {x : Letter B u r | x.1 ≠ 0})
    (n := (B^u-1)*B^(r+6)) (drop (pattern U T l.val) l) (fun _ => ord _)
  rw [Fintype.card_subtype_compl (· = l),Fintype.card_subtype_eq,Fintype.card_fin] at P
  obtain ⟨_,A,_⟩ := ht.product P
  obtain ⟨_,D⟩ := full (0 : Q B d)
  obtain ⟨_,Z,_⟩ := D.product A
  have M := Z.switch hB l.val
  rw [Fintype.card_fin] at M
  unfold corner mult
  rw [pow_succ B d,show ∀ x y z : ℕ, x*(y*B)*z = B*(y*(x*z)) by intros; ring]
  convert M using 1
  ext x
  simp [Good]

#print axioms slotPath
end GammaQ
