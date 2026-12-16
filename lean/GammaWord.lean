import GammaTensor
import GammaSeed
/-! An explicit diagonal word in subcube reflections. -/
noncomputable section
namespace Gamma
open Fiber75 Matrix Finset

def reflAt (i : A) (f : V (Fin 4)) : Op where
  toFun x l := x l - x i * f l
  map_add' x y := by ext; simp; ring
  map_smul' c x := by ext; simp; ring

def flipAt (i : A) : Op := reflAt i (fun l => if l = i then 2 else 0)

lemma flipAct (i l : A) (x : V (Fin 4)) :
    flipAt i x l = if l = i then - x l else x l := by
  by_cases e : l = i <;> simp [flipAt,reflAt,e]; ring

lemma flip_ok (i : A) : Realizes (flipAt i) := by
  apply signed _ pt (fun l : A => if l = i then -1 else 1)
  · intro l; split <;> simp
  · intro v h
    funext l; simpa using h l
  intro v l
  simp only [ev_pt,flipAct]
  split <;> simp

lemma reflect_ok (a : Tab 4) (ha : primitiveCircuit a) (i : A) (hi : a (pt i) = 8) :
    Realizes (reflAt i (fun l => res a l / 4)) := by
  let S := {r : X 4 // a r = 0 ∨ r = pt i}
  apply signed _ (fun x : S => x.val) (fun x => if x.val = pt i then -1 else 1)
  · intro x; split <;> simp
  · intro v h
    apply separating a ha i hi v
    · simpa using h ⟨pt i,Or.inr rfl⟩
    exact fun r hr => h ⟨r,Or.inl hr⟩
  intro x r
  rcases r with ⟨r,hr⟩
  dsimp only
  by_cases e : r = pt i
  · subst r
    simp [reflAt,res,hi]
    ring
  have H := res_ev _ ha.1 r
  rw [hr.resolve_right e,Int.cast_zero] at H
  simp only [e,↓reduceIte,one_mul]
  have E : ev r (reflAt i (fun l => res a l / 4) x) =
      ev r x - (x i / 4) * ev r (res a) := by
    simp only [ev,reflAt,LinearMap.coe_mk,AddHom.coe_mk,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    ring
  rw [E,H,mul_zero,sub_zero]

def shear (i j : A) (c : ℚ) : Op where
  toFun x l := if l = i then x l + c * x j else x l
  map_add' x y := by ext; simp; split <;> ring
  map_smul' d x := by ext; simp; split <;> ring

lemma half (i j : A) (ne : i ≠ j) (a : Tab 4) (ha : primitiveCircuit a)
    (hi : a (pt i) = 8) (hj : a (pt j) = 1) :
    Realizes (shear j i (1/2)) ∧ Realizes (shear j i (-1/2)) := by
  let R := reflAt i (fun l => res a l / 4)
  let F := flipAt j
  have Hr : Realizes R := reflect_ok a ha i hi
  have Hf : Realizes F := flip_ok j
  have E (x) (l) : R x l = x l - x i * (res a l / 4) := rfl
  have G (x) (l) : F x l = if l = j then -x l else x l := flipAct _ _ _
  have ei : res a i = 8 := by simp [res,hi]
  have ej : res a j = 1 := by simp [res,hj]
  have P : shear j i (1/2) = R ∘ₗ F ∘ₗ R ∘ₗ F := by
    apply LinearMap.ext
    intro x; funext l
    by_cases h : l = j <;>
      simp only [LinearMap.comp_apply,shear,LinearMap.coe_mk,AddHom.coe_mk,E,G,ei,ne,↓reduceIte] <;>
      simp [h,ej] <;> ring
  have N : shear j i (-1/2) = F ∘ₗ R ∘ₗ F ∘ₗ R := by
    apply LinearMap.ext
    intro x; funext l
    by_cases h : l = j <;>
      simp only [LinearMap.comp_apply,shear,LinearMap.coe_mk,AddHom.coe_mk,E,G,ei,ne,↓reduceIte] <;>
      simp [h,ej] <;> ring
  rw [P,N]
  exact ⟨Hr.comp (Hf.comp (Hr.comp Hf)),Hf.comp (Hr.comp (Hf.comp Hr))⟩

lemma twice (i j : A) (ne : i ≠ j) (c d : ℚ) (e : d = c + c)
    (h : Realizes (shear i j c)) : Realizes (shear i j d) := by
  have H : shear i j d = shear i j c ∘ₗ shear i j c := by
    apply LinearMap.ext
    intro x; funext l
    by_cases q : l = i <;> simp [shear,q,e,ne.symm]; ring
  rw [H]
  exact h.comp h

def weight (i j l : A) : ℤ := if l = i then 1 else if l = j then -1 else 0
def scale (i j : A) : Op := toLin' (diagonal (fun l => (2 : ℚ) ^ weight i j l))
theorem word : ∃ i j : A, i ≠ j ∧ Realizes (scale i j) := by
  obtain ⟨i,j,a,b,ne,ha,ai,aj,hb,bj,bi⟩ := seedPair
  obtain ⟨lp,ln⟩ := half i j ne a ha ai aj
  obtain ⟨up,un⟩ := half j i ne.symm b hb bj bi
  have U := twice i j ne _ 1 (by norm_num) up
  have L := twice j i ne.symm _ 1 (by norm_num) lp
  have L' := twice j i ne.symm _ (-1) (by norm_num) ln
  have W := twice j i ne.symm _ (-2) (by norm_num) L'
  refine ⟨i,j,ne,?_⟩
  have eq : scale i j = shear i j 1 ∘ₗ shear j i 1 ∘ₗ shear i j (-1/2) ∘ₗ shear j i (-2) := by
    apply LinearMap.ext
    intro x; funext l
    rw [scale,toLin'_apply,mulVec_diagonal]
    by_cases p : l = i <;> by_cases q : l = j <;>
      simp [weight,p,q,shear,ne,ne.symm] <;> ring
  rw [eq]
  exact U.comp (L.comp (un.comp W))

def score (i j : A) {n : ℕ} (a : Fin n → A) := ∑ l, weight i j (a l)

lemma scale_run (i j : A) (n) (v : V (Ax n)) (x : Cube (Ax n)) :
    run (scale i j) n v x = (2:ℚ) ^ score i j (blocks n x) * v x := by
  simp only [run,scale,LinearEquiv.symm_apply_apply,ten_diag,Function.comp_apply,
    mulVec_diagonal,Equiv.symm_apply_apply,score]
  congr 1
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => rw [prod_insert h,sum_insert h,ih,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
end Gamma
