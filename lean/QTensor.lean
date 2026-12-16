import QFrame
/- Rectangular tensor interpolation from GammaTensor, GammaBulk and GammaDenseInterp. -/
noncomputable section
namespace GammaQ
open Matrix Finset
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

namespace Bulk
open Matrix Finset
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

abbrev Ctx (l : Fin n) (α : Type) := {u : Fin n // u ≠ l} → α
def drop (x : Fin n → α) (l : Fin n) : Ctx l α := fun u => x u
def interp (v : α → ℚ) (X : ∀ l : Fin n, Ctx l α → ℚ) (x : Fin n → α) : ℚ :=
  ∑ l, v (x l) * X l (drop x l)

omit [Fintype α] in
/-- On a word with a distinguished letter in slot l, no other slot can contribute. -/
theorem readAt (v : α → ℚ) (P : Set α) (X : ∀ l : Fin n, Ctx l α → ℚ)
    (sparse : ∀ l c, (∃ u, c u ∈ P) → X l c = 0)
    (x : Fin n → α) (l : Fin n) (h : x l ∈ P) :
    interp v X x = v (x l) * X l (drop x l) := by
  apply sum_eq_single_of_mem l (mem_univ _)
  intro u _ ne
  rw [sparse u _ ⟨⟨l,ne.symm⟩,h⟩,mul_zero]

omit [Fintype β] in
theorem killed (R : Matrix β α ℚ) (v : α → ℚ) (hv : R *ᵥ v = 0)
    (X : ∀ l : Fin n, Ctx l α → ℚ) : ten n R *ᵥ interp v X = 0 := by
  funext a
  change (∑ x, (∏ l, R (a l) (x l)) * (∑ u, v (x u) * X u (drop x u))) = 0
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro u _
  let e := Equiv.funSplitAt u α
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, sum_comm]
  apply sum_eq_zero
  intro c _
  have hc (z : α) : drop (e.symm (z,c)) u = c :=
    congrArg Prod.snd (e.apply_symm_apply (z,c))
  have hz (z : α) : e.symm (z,c) u = z := congrArg Prod.fst (e.apply_symm_apply (z,c))
  have eq (z w : α) :
      ∏ l ∈ univ.erase u, R (a l) (e.symm (z,c) l) =
      ∏ l ∈ univ.erase u, R (a l) (e.symm (w,c) l) := by
    apply prod_congr rfl
    intro l hl
    have H := congrFun ((hc z).trans (hc w).symm) ⟨l,ne_of_mem_erase hl⟩
    exact congrArg (R (a l)) H
  by_cases ne : Nonempty α
  · obtain ⟨w⟩ := ne
    let B := ∏ l ∈ univ.erase u, R (a l) (e.symm (w,c) l)
    have H : ∑ z, R (a u) z * v z = 0 := congrFun hv (a u)
    calc
      _ = (∑ z, R (a u) z * v z) * (B * X u c) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro z _
        rw [← mul_prod_erase _ _ (mem_univ u),eq z w,hz,hc]
        unfold B
        ring
      _ = _ := by rw [H,zero_mul]
  · have : IsEmpty α := not_nonempty_iff.mp ne
    simp

def omitCol (R : Matrix β α ℚ) (i : α) : Matrix β {x : α // x ≠ i} ℚ :=
  R.submatrix id Subtype.val
def inner (i : α) (x : Fin n → {a : α // a ≠ i}) : Fin n → α := fun u => x u

theorem unique [DecidableEq α] (R : Matrix β α ℚ) (i : α)
    (hinj : Function.Injective (omitCol R i).mulVec) (f g : (Fin n → α) → ℚ)
    (he : ten n R *ᵥ f = ten n R *ᵥ g)
    (hb : ∀ x, (∃ u, x u = i) → f x = g x) : f = g := by
  classical
  let d := f - g
  have kd : ten n R *ᵥ d = 0 := by unfold d; rw [mulVec_sub,he,sub_self]
  have bd (x) (hx : ∃ u, x u = i) : d x = 0 := sub_eq_zero.mpr (hb _ hx)
  have hi : Function.Injective (inner (n := n) i) :=
    fun _ _ h => funext fun l => Subtype.ext (congrFun h l)
  have h : ten n (omitCol R i) *ᵥ (d ∘ inner i) = 0 := by
    funext a
    refine Eq.trans ?_ (congrFun kd a)
    apply Fintype.sum_of_injective (inner i) hi
    · intro x hx
      have ex : ∃ u, x u = i := by
        by_contra! h
        exact hx ⟨fun l => ⟨x l,h l⟩,rfl⟩
      simp [bd x ex]
    · intro x
      rfl
  have h0 := ten_inj n _ hinj (h.trans (mulVec_zero _).symm)
  apply sub_eq_zero.mp
  funext x
  by_cases j : ∃ u, x u = i
  · exact bd x j
  push Not at j
  exact congrFun h0 (fun u => ⟨x u,j u⟩)

theorem interpolate [DecidableEq α] (R : Matrix β α ℚ) (i : α)
    (hinj : Function.Injective (omitCol R i).mulVec) (P : Set α) (hi : i ∈ P)
    (v : α → ℚ) (hv : R *ᵥ v = 0) (vi : v i = 1)
    (X : ∀ l : Fin n, Ctx l α → ℚ) (sparse : ∀ l c, (∃ u, c u ∈ P) → X l c = 0) :
    ∃! y, ten n R *ᵥ y = 0 ∧ ∀ x l, x l = i → y x = X l (drop x l) := by
  have b (x : Fin n → α) (l : Fin n) (e : x l = i) : interp v X x = X l (drop x l) := by
    rw [readAt v P X sparse x l (e.symm ▸ hi),e,vi,one_mul]
  refine ⟨interp v X,⟨killed R v hv X,b⟩,?_⟩
  rintro y ⟨hy,by'⟩
  apply unique R i hinj y _ (hy.trans (killed R v hv X).symm)
  rintro x ⟨l,e⟩
  exact (by' x l e).trans (b x l e).symm
end Bulk
open Matrix Finset Bulk
variable {B : ℕ} {X : Type} [Box X B] [Fintype X] {n : ℕ}

lemma Rigid.matrix [DecidableEq X] {v : X → ℚ} {i : X} (h : Rigid v i) :
    ∃ (B : Type) (_ : Fintype B) (R : Matrix B X ℚ), (∀ j, Row (R j)) ∧ R *ᵥ v = 0 ∧
      Function.Injective (omitCol R i).mulVec := by
  classical
  let S := {r : Ix X → Fin (B+1) // ∑ x, boxTest r x * v x = 0}
  let R : Matrix S X ℚ := Matrix.of fun r x => boxTest r.val x
  have rig (w) (hw : R *ᵥ w = 0) (wi : w i = 0) : w = 0 := by
    refine h w ?_ wi
    intro r hr eq
    obtain ⟨a,rfl⟩ := all_rows hr
    exact congrFun hw ⟨a,eq⟩
  refine ⟨S,inferInstance,R,fun r => boxTest_row r.val,funext fun r => r.property,?_⟩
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
end GammaQ
