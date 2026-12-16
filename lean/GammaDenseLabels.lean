import GammaDensePath
import GammaDenseSeed

/-! Addressing ordinary contexts and the two helper channels. -/
noncomputable section
namespace Gamma.Dense
open Bulk Finset
section
variable {X Y Z W : Type} [Box X] [Fintype X] [Box Y] [Fintype Y]
  [Box Z] [Fintype Z] [Box W] [Fintype W]

def Lift (f : X → Y) := ∀ r, Row r → ∃ s, Row s ∧
  ∀ v : Y → ℚ, (∑ x, r x * v (f x)) = ∑ y, s y * v y

lemma Lift.edge {f : X → Y} (h : Lift f) {x y : X} (e : Edge x y) : Edge (f x) (f y) := by
  intro v w hw
  apply e (v ∘ f) (w ∘ f)
  intro r hr eq
  obtain ⟨s,hs,A⟩ := h r hr
  exact (A w).trans (hw _ hs ((A v).symm.trans eq))

lemma Lift.id : Lift (id : X → X) := fun _ hr => ⟨_,hr,fun _ => rfl⟩

lemma Lift.comp {g : Y → Z} {f : X → Y} (hg : Lift g) (hf : Lift f) : Lift (g ∘ f) := by
  intro r hr
  obtain ⟨s,hs,A⟩ := hf _ hr
  obtain ⟨t,ht,B⟩ := hg _ hs
  exact ⟨_,ht,fun v => (A (v ∘ g)).trans (B v)⟩

lemma Lift.fixL (a : Y) : Lift (fun x : X => (a,x)) := by
  classical
  exact fun r hr => ⟨_,(point a).pair hr,fun v => by simp [Fintype.sum_prod_type,ite_mul]⟩

lemma Lift.fixR (a : Y) : Lift (fun x : X => (x,a)) := by
  classical
  exact fun r hr => ⟨_,hr.pair (point a),fun v => by simp [Fintype.sum_prod_type,ite_mul,mul_ite]⟩

lemma Lift.pair {f : X → Y} {g : Z → W} (hf : Lift f) (hg : Lift g) :
    Lift (fun x : X × Z => (f x.1,g x.2)) := by
  rintro r ⟨p,hp,rp⟩
  let a := fun x : X => ∏ i : Ix X, p (.inl i) (enc x i)
  let b := fun z : Z => ∏ i : Ix Z, p (.inr i) (enc z i)
  have he (x : X) (z : Z) : r (x,z) = a x * b z := by
    rw [rp]; erw [Fintype.prod_sum_type (α₁ := Ix X) (α₂ := Ix Z)]; rfl
  obtain ⟨s,hs,A⟩ := hf a ⟨_,fun i => hp (.inl i),fun _ => rfl⟩
  obtain ⟨t,ht,B⟩ := hg b ⟨_,fun i => hp (.inr i),fun _ => rfl⟩
  refine ⟨_,hs.pair ht,fun v => ?_⟩
  simp only [Fintype.sum_prod_type,he,mul_assoc,← mul_sum]
  have E (x) := B (fun w => v (f x,w))
  simp only [E]
  exact A (fun y => ∑ w, t w * v (y,w))

lemma Lift.split {J : Type} [Fintype J] [DecidableEq J] (l : J) :
    Lift (Equiv.funSplitAt l X).symm := by
  let K := {i : J // i ≠ l}
  let E := Equiv.funSplitAt l X
  intro r hr
  refine ⟨r ∘ E,?_,fun v => ?_⟩
  · obtain ⟨p,hp,rp⟩ := hr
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
  · rw [← Equiv.sum_comp E]; change (∑ x, r (E x) * v (E.symm (E x))) = _; simp only [Equiv.symm_apply_apply,Function.comp_apply]
end

abbrev Q (j : ℕ) := Cube (Fin j)
abbrev Help := Bit × Bit
abbrev Letter (u r : ℕ) := Q u × Q r × Help × Bit
abbrev Layer (u r d n : ℕ) := Bit × Q d × (Fin n → Letter u r)
abbrev Site (u r d : ℕ) {n : ℕ} (l : Fin n) := Bit × Q d × Q r × Ctx l (Letter u r)
variable {u r d n : ℕ} {l : Fin n}

def fill {X : Type} (l : Fin n) (x : X) (c : Ctx l X) := (Equiv.funSplitAt l X).symm (x,c)
@[simp] lemma fill_at {X : Type} (l : Fin n) (x : X) (c : Ctx l X) : fill l x c l = x :=
  congrArg Prod.fst ((Equiv.funSplitAt l X).apply_symm_apply (x,c))
@[simp] lemma drop_fill {X : Type} (l : Fin n) (x : X) (c : Ctx l X) : drop (fill l x c) l = c :=
  congrArg Prod.snd ((Equiv.funSplitAt l X).apply_symm_apply (x,c))
lemma fill_ne {X : Type} (x : X) (c : Ctx l X) {i : Fin n} (hi : i ≠ l) :
    fill l x c i = c ⟨i,hi⟩ := congrFun (drop_fill ..) ⟨i,hi⟩
@[simp] lemma fill_drop {X : Type} (x : Fin n → X) (l) : fill l (x l) (drop x l) = x :=
  (Equiv.funSplitAt l X).symm_apply_apply x

def mark (t : Q r) (h : Help) (b : Bit) : Letter u r := (0,t,h,b)
def pos (l : Fin n) (x : Site u r d l) (h : Help) (b : Bit) : Layer u r d n :=
  (x.1,x.2.1,fill l (mark x.2.2.1 h b) x.2.2.2)
def Good (x : Site u r d l) := x.2.2.1 ≠ 0 ∧ ∀ i, (x.2.2.2 i).1 ≠ 0

lemma wireEdge {x y : Site u r d l} (e : Edge x y) (h : Help) (b : Bit) :
    Edge (pos l x h b) (pos l y h b) := by
  have P : Lift (fun t : Q r => (mark t h b : Letter u r)) :=
    (Lift.fixL 0).comp (Lift.fixR (h,b))
  exact (Lift.id.pair (Lift.id.pair ((Lift.split l).comp (P.pair Lift.id)))).edge e

lemma posEdge (x : Site u r d l) {h k : Help} {a b : Bit} (e : Edge (h,a) (k,b)) :
    Edge (pos l x h a) (pos l x k b) := by
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot l
  · rw [fill_at,fill_at]
    exact (e.right _).right _
  exact fun i hi => by rw [fill_ne _ _ hi,fill_ne _ _ hi]

def mult (u r d n : ℕ) := (2^r-1) * 2^(d+1) * ((2^u-1)*2^(r+3))^(n-1)

def ordinary (U : Q u) (T : Q r) (b : Bit) : Letter u r := (U,T,0,b)
def pattern (U : Q u) (T : Q r) (j : ℕ) : Fin n → Letter u r :=
  fun i => ordinary U T (if i.val < j then 1 else 0)
def sw (j : ℕ) : Bit := ⟨j%2,Nat.mod_lt _ (by decide)⟩
lemma sw_next (j : ℕ) : sw (j+1) = flip (sw j) := by
  unfold sw flip
  split <;> ext <;> simp_all <;> omega
def corner (U : Q u) (T : Q r) (l : Fin n) (j : ℕ) : Site u r d l :=
  (sw j,0,T,drop (pattern U T l.val) l)

lemma slotPath (U : Q u) (T : Q r) {U' T'}
    (hu : Trail {x | x ≠ 0} U U' (2^u-1))
    (ht : Trail {x | x ≠ 0} T T' (2^r-1)) (l : Fin n) :
    Trail {x : Site u r d l | Good x} (corner U T l l.val)
      (corner U T l (l.val+1)) (mult u r d n) := by
  have bit (b : Bit) : ∃ c, Trail Set.univ b c 2 := by
    have H : ({0} : Set Bit) ∪ {1} = Set.univ := by ext i; fin_cases i <;> simp
    have P := (Trail.one (0 : Bit)).join (.one 1) (by simp) (bitEdge _ _)
    rw [H] at P
    fin_cases b
    · exact ⟨_,P⟩
    exact ⟨_,P.rev⟩
  have ord (b) : ∃ z, Trail {x : Letter u r | x.1 ≠ 0} (ordinary U T b) z ((2^u-1)*2^(r+3)) := by
    obtain ⟨_,B⟩ := bit b
    obtain ⟨_,S⟩ := bit 0
    obtain ⟨_,G,_⟩ := S.product S
    obtain ⟨_,K,_⟩ := G.product B
    obtain ⟨_,V⟩ := full T
    obtain ⟨_,Y,_⟩ := V.product K
    obtain ⟨_,Z,_⟩ := hu.product Y
    rw [Fintype.card_fin,show 2^r * (2*2*2) = 2^(r+3) by rw [pow_add]; rfl] at Z
    simp only [Set.univ_prod_univ] at Z
    exact ⟨_,by rw [show {x : Letter u r | x.1 ≠ 0} =
      {x | x ≠ 0} ×ˢ Set.univ by ext; simp]; exact Z⟩
  obtain ⟨_,P⟩ := multi (s := {x : Letter u r | x.1 ≠ 0})
    (n := (2^u-1)*2^(r+3)) (drop (pattern U T l.val) l) (fun _ => ord _)
  rw [Fintype.card_subtype_compl (· = l),Fintype.card_subtype_eq,Fintype.card_fin] at P
  obtain ⟨_,A,_⟩ := ht.product P
  obtain ⟨_,D⟩ := full (0 : Q d)
  obtain ⟨_,Z,_⟩ := D.product A
  have M := Z.switch (sw l.val)
  rw [Fintype.card_fin] at M
  unfold corner
  rw [sw_next]
  unfold mult
  rw [pow_succ 2 d,show ∀ x y z : ℕ, x*(y*2)*z = y*(x*z)+y*(x*z) by intros; ring]
  convert M using 1
  ext x
  simp [Good]
end Gamma.Dense
