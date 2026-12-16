import GammaDenseSeed
/-! All rational solutions of a product slice interpolate their own boundary. -/
noncomputable section
namespace Gamma.Dense
open Fiber75 Matrix Finset Bulk
variable {X : Type} [Box X] [Fintype X] {n : ℕ}

lemma Rigid.matrix [DecidableEq X] {v : X → ℚ} {i : X} (h : Rigid v i) :
    ∃ (B : Type) (_ : Fintype B) (R : Matrix B X ℚ), (∀ j, Row (R j)) ∧ R *ᵥ v = 0 ∧
      Function.Injective (omitCol R i).mulVec := by
  classical
  let B := {r : Ix X → T // ∑ x, test r x * v x = 0}
  let R : Matrix B X ℚ := Matrix.of fun r x => test r.val x
  have rig (w) (hw : R *ᵥ w = 0) (wi : w i = 0) : w = 0 := by
    refine h w ?_ wi
    intro r hr eq
    obtain ⟨a,c,ha⟩ := normalize hr
    simp only [ha,mul_assoc,← mul_sum] at eq ⊢
    rcases mul_eq_zero.mp eq with e|e
    · simp [e]
    exact mul_eq_zero.mpr (.inr (congrFun hw ⟨a,e⟩))
  refine ⟨B,inferInstance,R,fun r => test_row r.val,funext fun r => r.property,?_⟩
  intro x y he
  let z := x - y
  let w (a : X) := if e : a ≠ i then z ⟨a,e⟩ else 0
  have kw : R *ᵥ w = 0 := by
    have H : omitCol R i *ᵥ z = 0 := by unfold z; rw [mulVec_sub,he,sub_self]
    funext a
    refine Eq.trans ?_ (congrFun H a)
    symm
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · intro b hb
      have e : b = i := by by_contra ne; exact hb ⟨⟨b,ne⟩,rfl⟩
      simp [w,e]
    · intro b
      simp [w,b.property,omitCol]
  have E := rig w kw (by simp [w])
  apply sub_eq_zero.mp
  funext b
  simpa [w,b.property,z] using congrFun E b.val

lemma Rigid.bulk {v : X → ℚ} {i : X} (h : Rigid v i) (hi : v i = 1) (P : Set X)
    (ip : i ∈ P) (f : ∀ l : Fin n, Ctx l X → ℚ)
    (sparse : ∀ l c, (∃ j, c j ∈ P) → f l c = 0)
    (w) (hw : Keeps (interp v f) w) :
    ∃ g : ∀ l : Fin n, Ctx l X → ℚ,
      (∀ l c, (∃ j, c j ∈ P) → g l c = 0) ∧ w = interp v g := by
  classical
  obtain ⟨B,fb,R,rows,hv,inj⟩ := h.matrix
  have kw : ten n R *ᵥ w = 0 := by
    funext a
    exact hw _ (Row.pi (fun l => rows (a l))) (congrFun (killed R v hv f) a)
  let g (l : Fin n) (c : Ctx l X) := w ((Equiv.funSplitAt l X).symm (i,c))
  have sg (l) (c) (e : ∃ j, c j ∈ P) : g l c = 0 := by
    apply hw.zero
    let x := (Equiv.funSplitAt l X).symm (i,c)
    have xl : x l = i := congrArg Prod.fst ((Equiv.funSplitAt l X).apply_symm_apply (i,c))
    have xc : drop x l = c := congrArg Prod.snd ((Equiv.funSplitAt l X).apply_symm_apply (i,c))
    rw [readAt v P f sparse x l (xl.symm ▸ ip),xc,sparse _ _ e,mul_zero]
  refine ⟨g,sg,unique R i inj _ _ (kw.trans (killed R v hv g).symm) ?_⟩
  rintro x ⟨l,e⟩
  rw [readAt v P g sg x l (e.symm ▸ ip),e,hi,one_mul]
  unfold g
  rw [← e]
  exact congrArg w ((Equiv.funSplitAt l X).symm_apply_apply x).symm
end Gamma.Dense
