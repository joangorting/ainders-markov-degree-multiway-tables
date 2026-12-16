import QBulk
import QRate

/- Physical lines in product coordinates. The color is a sum in the additive
   group of residues, so the argument applies without a primality assumption. -/
noncomputable section
namespace GammaQ
open Finset
variable {B : ℕ} {X Y : Type} [Box X B] [Box Y B]

def Axis (p : Fin B → X) := ∃ i : Ix X, (∀ t, enc (p t) i = t) ∧
  ∀ j, j ≠ i → ∀ t u, enc (p t) j = enc (p u) j
def Edge (x y : X) := ∃ (p : Fin B → X) (a b : Fin B), Axis p ∧ p a = x ∧ p b = y
lemma digitAxis : Axis (id : Fin B → Fin B) :=
  ⟨(),fun _ => rfl,fun _ h => (h rfl).elim⟩
lemma bitEdge (a b : Fin B) : Edge a b := ⟨id,a,b,digitAxis,rfl,rfl⟩
lemma Axis.left {p : Fin B → X} (h : Axis p) (y : Y) : Axis fun t => (p t,y) := by
  obtain ⟨i,a,c⟩ := h
  refine ⟨.inl i,a,?_⟩
  rintro (j|j) hj
  · exact c j fun e => hj (congrArg Sum.inl e)
  exact fun _ _ => rfl
lemma Axis.right {p : Fin B → X} (h : Axis p) (y : Y) : Axis fun t => (y,p t) := by
  obtain ⟨i,a,c⟩ := h
  refine ⟨.inr i,a,?_⟩
  rintro (j|j) hj
  · exact fun _ _ => rfl
  exact c j fun e => hj (congrArg Sum.inr e)
lemma Edge.symm {x y : X} (h : Edge x y) : Edge y x := by
  obtain ⟨p,a,b,h,rfl,rfl⟩ := h
  exact ⟨p,b,a,h,rfl,rfl⟩
lemma Edge.left {x y : X} (h : Edge x y) (z : Y) : Edge (x,z) (y,z) := by
  obtain ⟨p,a,b,h,rfl,rfl⟩ := h
  exact ⟨_,a,b,h.left z,rfl,rfl⟩
lemma Edge.right {x y : X} (h : Edge x y) (z : Y) : Edge (z,x) (z,y) := by
  obtain ⟨p,a,b,h,rfl,rfl⟩ := h
  exact ⟨_,a,b,h.right z,rfl,rfl⟩

lemma Axis.injective {p : Fin B → X} (h : Axis p) : Function.Injective p := by
  obtain ⟨i,e,_⟩ := h
  intro t u eq
  rw [← e t,eq,e]

lemma Axis.keeps [Fintype X] {p : Fin B → X} (h : Axis p)
    {v w} (hw : Keeps v w) (a : Fin B) (e : ∑ t, v (p t) = 0) : ∑ t, w (p t) = 0 := by
  classical
  have inj := h.injective
  obtain ⟨i,hi,c⟩ := h
  let f (j : Ix X) (t : Fin B) : ℚ := if j = i then 1 else if t = enc (p a) j then 1 else 0
  let r (x : X) := ∏ j, f j (enc x j)
  have hr : Row r := by
    refine ⟨f,fun j => ?_,fun _ => rfl⟩
    by_cases h : j = i
    · exact .inl (by simp [f,h])
    exact .inr ⟨enc (p a) j,by simp [f,h]⟩
  have E (u : X → ℚ) : ∑ t, u (p t) = ∑ x, r x * u x := by
    apply Fintype.sum_of_injective p inj
    · intro x hx
      obtain ⟨j,hj,hne⟩ : ∃ j, j ≠ i ∧ enc x j ≠ enc (p a) j := by
        by_contra! h
        refine hx ⟨enc x i,enc.injective (funext fun j => ?_)⟩
        by_cases e : j = i
        · subst j; exact hi _
        exact (c j e _ a).trans (h j e).symm
      unfold r
      rw [prod_eq_zero (mem_univ j) (by simp [f,hj,hne]),zero_mul]
    intro t
    have H : r (p t) = 1 := prod_eq_one fun j _ => by
      by_cases hj : j = i
      · simp [f,hj]
      simp [f,hj,c j hj t a]
    rw [H,one_mul]
  exact (E w).trans (hw _ hr ((E v).symm.trans e))

def color (x : X) : ZMod B := ∑ i, ((enc x i).val : ZMod B)

lemma Axis.separate {p : Fin B → X} (h : Axis p) (a b t)
    (e : color (p t) = color (p a) ∨ color (p t) = color (p b)) : t = a ∨ t = b := by
  obtain ⟨i,hi,c⟩ := h
  classical
  let k := ∑ j ∈ univ.erase i, ((enc (p a) j).val : ZMod B)
  have E (u) : color (p u) = k + (u.val : ZMod B) := by
    unfold color
    rw [← sum_erase_add _ _ (mem_univ i),hi]
    exact congrArg (· + (u.val : ZMod B)) (sum_congr rfl fun j hj => by rw [c j (ne_of_mem_erase hj) u a])
  simp only [E] at e
  have inj (x y : Fin B) (eq : (x.val : ZMod B) = y.val) : x = y := by
    apply Fin.ext
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using
      congrArg ZMod.val eq
  exact (ReviewQ.isolate k _ _ _ e).imp (inj t a) (inj t b)

lemma Edge.colors {x y : X} (e : Edge x y) (ne : x ≠ y) : color x ≠ color y := by
  obtain ⟨p,a,b,h,rfl,rfl⟩ := e
  intro eq
  exact ne (congrArg p ((h.separate b b a (.inl eq)).elim id id))

lemma splitAxis {J : Type} [Fintype J] [DecidableEq J] (l : J)
    {p : Fin B → X × ({i : J // i ≠ l} → X)} (h : Axis p) :
    Axis (fun t => (Equiv.funSplitAt l X).symm (p t)) := by
  let K := {i : J // i ≠ l}
  let T : (J × Ix X) ≃ (Ix X ⊕ K × Ix X) :=
    { toFun := fun j => if h : j.1 = l then .inl j.2 else .inr (⟨j.1,h⟩,j.2)
      invFun := Sum.elim (fun i => (l,i)) (fun j => (j.1.val,j.2))
      left_inv := by rintro ⟨j,i⟩; by_cases h : j = l <;> simp [h]
      right_inv := by rintro (i|⟨j,i⟩); · simp
                      simp [j.property] }
  have E (t) (j : J × Ix X) : enc ((Equiv.funSplitAt l X).symm (p t)) j = enc (p t) (T j) := by
    obtain ⟨j,i⟩ := j
    let y := (Equiv.funSplitAt l X).symm (p t)
    have em : y l = (p t).1 := congrArg Prod.fst ((Equiv.funSplitAt l X).apply_symm_apply _)
    have eo (h : j ≠ l) : y j = (p t).2 ⟨j,h⟩ :=
      congrFun (congrArg Prod.snd ((Equiv.funSplitAt l X).apply_symm_apply _)) ⟨j,h⟩
    change enc (y j) i = _
    by_cases h : j = l
    · subst j; rw [em]; simp only [T,Equiv.coe_fn_mk]; rfl
    rw [eo h]; simp only [T,Equiv.coe_fn_mk,dite_eq_right h]; rfl
  obtain ⟨i,hi,c⟩ := h
  refine ⟨T.symm i,fun t => ?_,fun j hj t u => ?_⟩
  · rw [E,T.apply_symm_apply,hi]
  rw [E,E]
  exact c _ (fun e => hj (T.eq_symm_apply.mpr e)) t u

end GammaQ
