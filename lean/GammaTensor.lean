import GammaPack
/-! Multiplicative closure of local transformations computable on every
tensor power with a fixed set of registers. -/
noncomputable section
namespace Gamma
open Fiber75 Matrix Finset

abbrev A := Cube (Fin 4)
abbrev Op := V (Fin 4) →ₗ[ℚ] V (Fin 4)
abbrev Ax (n : ℕ) := Fin n × Fin 4
def blocks (n : ℕ) : Cube (Ax n) ≃ (Fin n → A) := Equiv.curry _ _ _
def ten {α β : Type} (n : ℕ) (M : Matrix α β ℚ) : Matrix (Fin n → α) (Fin n → β) ℚ :=
  Matrix.of fun i j => ∏ l, M (i l) (j l)

lemma ten_mul {α β γ : Type} [Fintype β] (n : ℕ) (M : Matrix α β ℚ) (N : Matrix β γ ℚ) :
    ten n (M * N) = ten n M * ten n N := by
  ext i j
  simp only [ten, of_apply, mul_apply, Fintype.prod_sum,prod_mul_distrib]

lemma ten_diag {α : Type} [DecidableEq α] (n : ℕ) (d : α → ℚ) :
    ten n (diagonal d) = diagonal (fun i => ∏ l, d (i l)) := by
  ext i j
  simp only [ten,of_apply,diagonal_apply,Fintype.prod_ite_zero,← funext_iff]

lemma ten_inj {α β : Type} [Fintype α] [Fintype β] (n : ℕ) (M : Matrix α β ℚ)
    (h : Function.Injective M.mulVec) : Function.Injective (ten n M).mulVec := by
  classical
  obtain ⟨g,hg⟩ := (toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let N := toLin'.symm g
  have inv : N * M = 1 := by
    apply toLin'.injective
    rw [toLin'_mul, show toLin' N = g from toLin'.apply_symm_apply _, hg, toLin'_one]
  have e : ten n (1 : Matrix β β ℚ) = 1 := by
    rw [← diagonal_one, ten_diag]
    simp
  intro x y he
  have H := congrArg (ten n N).mulVec he
  simpa only [mulVec_mulVec,← ten_mul,inv,e,one_mulVec] using H

def run (F : Op) (n : ℕ) (v : V (Ax n)) : V (Ax n) :=
  ((ten n (toLin'.symm F)) *ᵥ (v ∘ (blocks n).symm)) ∘ (blocks n)

def Realizes (F : Op) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (i j : σ), ∀ (n : ℕ) (v : V (Ax n)),
    ∃ t : σ → V (Ax n), t i = v ∧ t j = run F n v ∧
      ∀ w, Tracks t w → w j = run F n (w i)

lemma run_comp (F G : Op) (n : ℕ) (v : V (Ax n)) :
    run (F ∘ₗ G) n v = run F n (run G n v) := by
  have h : (toLin'.symm (F ∘ₗ G)) = toLin'.symm F * toLin'.symm G := by
    apply toLin'.injective
    simp [toLin'_mul]
  simp only [run,h,ten_mul,Function.comp_assoc,mulVec_mulVec,Equiv.self_comp_symm,Function.comp_id]

lemma Realizes.comp {F G : Op} (hf : Realizes F) (hg : Realizes G) :
    Realizes (F ∘ₗ G) := by
  obtain ⟨σ,s,i,j,hs⟩ := hf
  obtain ⟨τ,t,a,b,ht⟩ := hg
  refine ⟨σ ⊕ τ,inferInstance,.inr a,.inl j,?_⟩
  intro n v
  obtain ⟨x,xa,xb,hx⟩ := ht n v
  obtain ⟨y,yi,yj,hy⟩ := hs n (run G n v)
  refine ⟨Sum.elim y x,xa,by rw [run_comp]; exact yj,?_⟩
  intro w hw
  have eq : w (.inl i) = w (.inr b) := funext fun l =>
    hw.eq _ _ l (show y i l = x b l by rw [yi,xb])
  have Y : w (.inl j) = run F n (w (.inl i)) := hy _ (hw.pre Sum.inl)
  have X : w (.inr b) = run G n (w (.inr a)) := hx _ (hw.pre Sum.inr)
  rw [run_comp,Y,eq,X]

def rows {α : Type} (r : α → X 4) := Matrix.of fun a b => coeff (r a) b
lemma measured {α : Type} (r : α → X 4) (x : V (Fin 4)) (a : α) :
    (rows r *ᵥ x) a = ev (r a) x := by
  unfold ev mulVec dotProduct rows
  simp only [of_apply]
  congr 1
  ext; simp

lemma measuredN {α : Type} (r : α → X 4) (n : ℕ) (x : V (Ax n)) (a : Fin n → α) :
    (ten n (rows r) *ᵥ (x ∘ (blocks n).symm)) a =
      ev (fun i => r (a i.1) i.2) x := by
  rw [ev_eq]
  simp only [mulVec, dotProduct]
  apply Fintype.sum_equiv (blocks n).symm
  intro b
  simp [ten,rows,coeff,Fintype.prod_prod_type,blocks]

theorem signed {α : Type} [Fintype α] (F : Op) (r : α → X 4) (d : α → ℚ)
    (hd : ∀ a, d a = 1 ∨ d a = -1)
    (sep : ∀ v : V (Fin 4), (∀ a, ev (r a) v = 0) → v = 0)
    (act : ∀ v a, ev (r a) (F v) = d a * ev (r a) v) : Realizes F := by
  classical
  have inj : Function.Injective (rows r).mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    apply sep
    intro a
    rw [← measured,mulVec_sub,h,sub_self]; rfl
  have e : rows r * toLin'.symm F = diagonal d * rows r := by
    apply Matrix.mulVec_injective
    funext x a
    rw [← mulVec_mulVec, ← mulVec_mulVec,mulVec_diagonal,measured,measured,
      ← toLin'_apply,toLin'.apply_symm_apply,act]
  have aux (n) (x : V (Ax n)) (a : Fin n → α) :
      ev (fun i => r (a i.1) i.2) (run F n x) =
        (∏ l, d (a l)) * ev (fun i => r (a i.1) i.2) x := by
    rw [← measuredN r n _ a,← measuredN r n x a]
    simp only [run,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,mulVec_mulVec,
      ← ten_mul,e]
    rw [ten_mul,ten_diag,← mulVec_mulVec,mulVec_diagonal]
  refine ⟨Bool,inferInstance,false,true,fun n v =>
    ⟨fun b => if b then run F n v else v,rfl,rfl,?_⟩⟩
  intro w hw
  have J : w true ∘ (blocks n).symm = run F n (w false) ∘ (blocks n).symm := by
    apply ten_inj n _ inj
    funext a
    rw [measuredN,measuredN,aux]
    apply hw true false
    · have hprod (s : Finset (Fin n)) :
          (∏ l ∈ s, d (a l)) = 1 ∨ (∏ l ∈ s, d (a l)) = -1 := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [prod_insert hi]
          rcases ih with H|H <;> rcases hd (a i) with G|G <;> norm_num [H,G]
      exact hprod _
    · exact aux n v a
  exact (blocks n).symm.surjective.injective_comp_right J
end Gamma
