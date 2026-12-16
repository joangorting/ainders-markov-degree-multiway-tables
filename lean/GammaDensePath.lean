import GammaDenseFrame
/-! Simple paths by disjoint concatenation. The length counts vertices. -/
noncomputable section
namespace Gamma.Dense
open Set
variable {X Y : Type} [Box X] [Fintype X] [Box Y] [Fintype Y]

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
      intro f g H
      apply e (f ∘ E.symm) (g ∘ E.symm)
      intro r hr eq
      have rr : Row (r ∘ E) := by
        obtain ⟨p,hp,rp⟩ := hr
        let q (j : J × Ix X) := if h : j.1 = l then p (.inl j.2) else p (.inr (⟨j.1,h⟩,j.2))
        refine ⟨q,fun j => by unfold q; split <;> apply hp,fun y => ?_⟩
        let T : (J × Ix X) ≃ (Ix X ⊕ K × Ix X) :=
          { toFun := fun j => if h : j.1 = l then .inl j.2 else .inr (⟨j.1,h⟩,j.2)
            invFun := Sum.elim (fun i => (l,i)) (fun j => (j.1.val,j.2))
            left_inv := by rintro ⟨j,i⟩; by_cases h : j = l <;> simp [h]
            right_inv := by rintro (i|⟨j,i⟩); · simp
                            simp [j.property] }
        rw [Function.comp_apply,rp]
        symm
        apply Fintype.prod_equiv T
        rintro ⟨j,i⟩
        by_cases h : j = l
        · subst j; simp only [q,T,Equiv.coe_fn_mk,dite_eq_left rfl]; rfl
        simp only [q,T,Equiv.coe_fn_mk,dite_eq_right h]; rfl
      have A (w : (J → X) → ℚ) :
          ∑ y, r y * (w ∘ E.symm) y = ∑ z, (r ∘ E) z * w z := by
        rw [← Equiv.sum_comp E]; simp
      rw [A]
      exact H _ rr ((A _).symm.trans eq)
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

lemma full {L : Type} [Fintype L] [DecidableEq L] (a : Cube L) :
    ∃ b, Trail univ a b (2^Fintype.card L) := by
  have H (i : L) : ∃ z, Trail univ (a i) z 2 := by
    generalize a i = t
    have aux (x y : Bit) (h : x ≠ y) : Trail univ x y 2 := by
      rw [show (univ : Set Bit) = {x} ∪ {y} by ext j; simp; revert j; fin_cases x <;> fin_cases y <;> simp_all]
      exact (.join (.one _) (.one _) (by simp [h]) (bitEdge x y))
    fin_cases t
    · exact ⟨1,aux _ _ (by decide)⟩
    exact ⟨0,aux _ _ (by decide)⟩
  simpa using multi a H

lemma nonzero (r : ℕ) (hr : 0 < r) :
    ∃ a b : Cube (Fin r), Edge 0 a ∧ Trail {x | x ≠ 0} a b (2^r-1) := by
  obtain ⟨b,hb⟩ := full (0 : Cube (Fin r))
  rw [Fintype.card_fin] at hb
  rcases hb.trim with ⟨_,_,eq⟩|⟨a,e,t⟩
  · have := one_lt_pow₀ (show 1 < (2:ℕ) by decide) hr.ne'
    omega
  exact ⟨a,b,e,by rw [show {x : Cube (Fin r) | x ≠ 0} = univ \ {0} by ext; simp]; exact t⟩
end Gamma.Dense

namespace Gamma.Dense
open Set
variable {X : Type} [Box X] [Fintype X] {s : Set X} {a b : X} {n : ℕ}

/-- Alternating colors identify incoming and outgoing helper cells. -/
lemma Trail.run (h : Trail s a b n) (H : ℚ) (start : Bool) :
    ∃ (f : X → ℚ) (c : X → Bool), f a = 1 ∧ c a = start ∧ H * f b = H^n ∧
      ∀ g : X → ℚ, g a = 0 →
      (∀ x ∈ s, ∀ y ∈ s, Edge x y → c x ≠ c y → H * f x = f y → g x = 0 → g y = 0) →
      ∀ x ∈ s, g x = 0 := by
  classical
  induction h generalizing start with
  | one => exact ⟨fun _ => 1,fun _ => start,rfl,rfl,by simp,fun _ e _ _ eq => (mem_singleton_iff.mp eq).symm ▸ e⟩
  | @join s t a b u z n m L R dis e l r =>
    obtain ⟨f,c,fa,ca,fb,lf⟩ := l start
    obtain ⟨p,q,pu,qu,pz,rp⟩ := r (!c b)
    let F x := if x ∈ s then f x else H^n * p x
    let C x := if x ∈ s then c x else q x
    have fs (x) (hx : x ∈ s) : F x = f x := ite_eq_left hx
    have cs (x) (hx : x ∈ s) : C x = c x := ite_eq_left hx
    have ft (x) (hx : x ∈ t) : F x = H^n * p x := ite_eq_right (disjoint_right.mp dis hx)
    have ct (x) (hx : x ∈ t) : C x = q x := ite_eq_right (disjoint_right.mp dis hx)
    refine ⟨F,C,(fs _ L.ends.1).trans fa,(cs _ L.ends.1).trans ca,?_,?_⟩
    · rw [ft _ R.ends.2.1,mul_left_comm,pz,pow_add]
    intro g ga step
    have left := lf g ga fun x hx y hy xy ne eq =>
      step x (.inl hx) y (.inl hy) xy (by rwa [cs _ hx,cs _ hy]) (by rwa [fs _ hx,fs _ hy])
    have gu := step b (.inl L.ends.2.1) u (.inr R.ends.1) e
      (by rw [cs _ L.ends.2.1,ct _ R.ends.1,qu]; cases c b <;> decide)
      (by rw [fs _ L.ends.2.1,ft _ R.ends.1,pu,mul_one,fb]) (left _ L.ends.2.1)
    have right := rp g gu fun x hx y hy xy ne eq =>
      step x (.inr hx) y (.inr hy) xy (by rwa [ct _ hx,ct _ hy])
        (by rw [ft _ hx,ft _ hy,mul_left_comm,eq])
    exact fun x hx => Or.elim hx (left x) (right x)

def flip (b : Bit) : Bit := if b = 0 then 1 else 0
lemma flip_ne (b : Bit) : flip b ≠ b := by fin_cases b <;> decide
lemma Trail.switch (h : Trail s a b n) (i : Bit) :
    Trail (univ ×ˢ s) (i,a) (flip i,a) (n+n) := by
  have side (j : Bit) := h.map (Prod.mk j) (fun _ _ e => congrArg Prod.snd e)
    (fun _ _ e => e.right j)
  have he : univ ×ˢ s = Prod.mk i '' s ∪ Prod.mk (flip i) '' s := by
    ext ⟨j,x⟩
    have : j = i ∨ j = flip i := by revert j; fin_cases i <;> decide
    simp; grind
  rw [he]
  apply (side i).join (side _).rev _ ((bitEdge _ _).left _)
  rw [disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
  exact flip_ne i (congrArg Prod.fst e)

end Gamma.Dense
