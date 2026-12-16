import QPaint
/- Physical single-axis parameterizations of the guarded bridges and tail. -/
noncomputable section
namespace GammaQ
open Bulk
variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r} {l k : Fin n}

omit [NeZero B] in
lemma axisSlot {X : Type} [Box X B] (l : Fin n) (p : Fin B → Fin n → X)
    (h : Axis (fun t => p t l)) (e : ∀ j, j ≠ l → ∀ t v, p t j = p v j) : Axis p := by
  obtain ⟨i,hi,c⟩ := h
  refine ⟨(l,i),hi,?_⟩
  rintro ⟨j,k⟩ ne t v
  by_cases eq : j = l
  · subst j; exact c k (fun h => ne (by rw [h])) t v
  exact congrArg (fun x => enc x k) (e j eq t v)

lemma barL (U : Q B u) (T : Q B r) (l k : Fin n)
    (a : Fin B → Q B u) (b : Q B u) (g : Fin B → Fin B) (h : Fin B)
    (ax : Axis (fun t => (a t,T,((0 : Pair B),(0 : Pair B),g t),(1 : Fin B)))) :
    Axis (fun t => (bar U T l k (a t) b (g t) h : Layer B u r d n)) := by
  unfold bar
  apply Axis.right
  apply Axis.right
  apply axisSlot l
  · simp only [ite_true]; exact ax
  intro j hj t v
  simp only [hj,ite_false]

lemma barR (U : Q B u) (T : Q B r) (ne : k ≠ l)
    (a : Q B u) (b : Fin B → Q B u) (g : Fin B) (h : Fin B → Fin B)
    (ax : Axis (fun t => (b t,T,((0 : Pair B),(0 : Pair B),h t),(0 : Fin B)))) :
    Axis (fun t => (bar U T l k a (b t) g (h t) : Layer B u r d n)) := by
  unfold bar
  apply Axis.right
  apply Axis.right
  apply axisSlot k
  · simp only [ite_true,ne,ite_false]; exact ax
  intro j hj t v
  simp only [hj,ite_false]

lemma bar_start (nx : k.val = l.val+1) :
    (bar U T l k 0 U 0 0 : Layer B u r d n) = last U T l := by
  unfold last loc pos corner bar
  simp only [nx,Prod.mk.injEq,true_and]
  funext j
  by_cases e : j = l
  · subst j; simp [mark]
  rw [fill_ne _ _ e]
  have lt : j.val < l.val+1 ↔ j.val < l.val := by omega
  by_cases f : j = k
  · subst j; simp [e,drop,pattern,ordinary,show ¬ k.val < l.val by omega]
  simp [e,f,drop,pattern,lt]

lemma bar_stop (nx : k.val = l.val+1) :
    (bar U T l k U 0 0 0 : Layer B u r d n) = first U T k := by
  unfold first loc pos corner bar
  simp only [Prod.mk.injEq,true_and]
  funext j
  by_cases e : j = k
  · subst j; simp [show k ≠ l by omega,mark]
  rw [fill_ne _ _ e]
  by_cases f : j = l
  · subst j; simp [drop,pattern,ordinary,show l.val < k.val by omega]
  simp [e,f,drop]

def gate (U : Q B u) (T : Q B r) (l : Fin n) (j : ℕ) (i : Fin B) (a : Q B u) :
    Layer B u r d n :=
  (sw B j,0,fill l (a,T,0,i) (drop (pattern U T l.val) l))

lemma gate_axis (U : Q B u) (T : Q B r) (l : Fin n) (j : ℕ) (i : Fin B)
    {p : Fin B → Q B u} (h : Axis p) :
    Axis (fun t => (gate U T l j i (p t) : Layer B u r d n)) :=
  ((((h.left (T,(0 : Help B),i)).fillSlot (drop (pattern U T l.val) l)).right (0 : Q B d)).right _)

lemma gate_start (hl : l.val = 0) :
    (gate U T l l.val 0 U : Layer B u r d n) = plain U T 0 0 := by
  unfold gate plain
  rw [hl]
  exact Prod.ext rfl (Prod.ext rfl (fill_drop (pattern U T 0) l))

lemma gate_end (hl : l.val+1 = n) :
    (gate U T l (l.val+1) 1 U : Layer B u r d n) = plain U T (sw B n) n := by
  unfold gate plain
  rw [hl]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases h : j = l
  · subst j; simp [pattern,l.isLt,ordinary]
  dsimp only
  rw [fill_ne _ _ h]
  simp [drop,pattern,show j.val < l.val by omega,j.isLt]

def reset (U : Q B u) (T : Q B r) (l : Fin n) (t : Fin B) : Layer B u r d n :=
  (0,0,fun j => ordinary U T (if j = l then t else if j.val < l.val then 1 else 0))

lemma reset_axis (U : Q B u) (T : Q B r) (l : Fin n) :
    Axis (reset U T l : Fin B → Layer B u r d n) := by
  unfold reset
  apply Axis.right
  apply Axis.right
  apply axisSlot l
  · simp only [ite_true]
    exact ((digitAxis.right (0 : Help B)).right T).right U
  intro j hj t v
  simp [hj]

lemma reset_one : (reset U T l 1 : Layer B u r d n) = plain U T 0 (l.val+1) := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases e : j = l
  · subst j; simp [reset,plain,pattern]
  have lt : j.val < l.val+1 ↔ j.val < l.val := by omega
  simp only [reset,plain,pattern,e,ite_false,lt]
lemma reset_zero : (reset U T l 0 : Layer B u r d n) = plain U T 0 l.val := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  by_cases e : j = l
  · subst j; simp [reset,plain,pattern]
  simp [reset,plain,pattern,e]
end GammaQ
