import QFrame
/- The fifteen GammaEight tests, followed by extension by zero and six axes. -/
noncomputable section
namespace GammaQ
open Finset
variable {B : ℕ} [NeZero B]

lemma digits_ne (hB : 2 ≤ B) : (0 : Fin B) ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < B)] at hh

namespace Eight
abbrev Bit := Fin 2
abbrev Four (B : ℕ) := Fin B × Fin B × Fin B × Fin B
def index4 (x : Four 2) : ℕ := 8*x.1.val + 4*x.2.1.val + 2*x.2.2.1.val + x.2.2.2.val
def cofs : Fin 16 → ℤ := ![1,-8,-1,5,-1,6,0,-5,0,2,1,-3,2,-2,-1,5]
def raw4 (x : Four 2) : ℤ := cofs ⟨index4 x % 16, Nat.mod_lt _ (by decide)⟩
def gain4 (x : Four 2) : ℚ := raw4 x
def factor4 (i : ℕ) (x : Fin B) : ℚ :=
  if i%3 = 2 then 1 else if x = (if i%3 = 0 then 0 else 1) then 1 else 0
def test4 (i : ℕ) (x : Four B) :=
  factor4 (i/27) x.1 * (factor4 (i/9) x.2.1 * (factor4 (i/3) x.2.2.1 * factor4 i x.2.2.2))
lemma row4 (i : ℕ) : Row (test4 (B := B) i) := by
  have one (j) : Row (factor4 (B := B) j) := by
    refine ⟨fun _ => factor4 j,fun _ => ?_,fun _ => by erw [Fintype.prod_unique (ι := Unit)]; rfl⟩
    by_cases h : j%3 = 2
    · exact .inl (by simp [factor4,h])
    exact .inr ⟨if j%3 = 0 then 0 else 1,by simp [factor4,h]⟩
  exact (one _).pair ((one _).pair ((one _).pair (one _)))
def rows4 : Fin 15 → ℕ := ![48,6,22,38,46,67,27,12,17,35,18,69,74,79,57]

set_option maxHeartbeats 6000000 in
lemma verified4 (i : Fin 15) : ∑ x, test4 (rows4 i) x * gain4 x = 0 := by
  fin_cases i <;>
    norm_num [rows4,Fintype.sum_prod_type,Fin.sum_univ_two,test4,factor4,
      gain4,raw4,cofs,index4,Fin.reduceFinMk]

def start4 : Four 2 := (0,0,0,0)
def end4 : Four 2 := (0,0,0,1)

set_option maxHeartbeats 6000000 in
lemma rigid4 (w : Four 2 → ℚ) (e : ∀ i, ∑ x, test4 (rows4 i) x * w x = 0)
    (h : w start4 = 0) : w = 0 := by
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  have e6 := e 6
  have e7 := e 7
  have e8 := e 8
  have e9 := e 9
  have e10 := e 10
  have e11 := e 11
  have e12 := e 12
  have e13 := e 13
  have e14 := e 14
  norm_num [start4,rows4,Fintype.sum_prod_type,Fin.sum_univ_two,test4,factor4] at h e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  funext ⟨a,b,c,d⟩
  change w (a,b,c,d) = 0
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num <;> linarith

def put (x : Bit) : Fin B := if x = 0 then 0 else 1
def incl (x : Four 2) : Four B := (put x.1,put x.2.1,put x.2.2.1,put x.2.2.2)
lemma inj (hB : 2 ≤ B) : Function.Injective (incl (B := B)) := by
  have H : Function.Injective (put (B := B)) := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [put,digits_ne hB,(digits_ne hB).symm]
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
  simp [incl,H.eq_iff]

lemma compat (hB : 2 ≤ B) (i : ℕ) (x : Four 2) :
    test4 i (incl (B := B) x) = test4 i x := by
  have one (j : ℕ) (a : Bit) : factor4 j (put (B := B) a) = factor4 j a := by
    fin_cases a <;> unfold factor4 put <;> split_ifs <;>
      simp_all [digits_ne hB,(digits_ne hB).symm]
  simp only [test4,incl,one]

lemma lifted (hB : 2 ≤ B) :
    ∃ v : Four B → ℚ, Rigid v (0,0,0,0) ∧ v (0,0,0,0) = 1 ∧ v (0,0,0,1) = -8 ∧
      ∀ i, i ≠ 0 → i ≠ 1 → v (0,0,0,i) = 0 := by
  classical
  let e := incl (B := B)
  let v (x : Four B) := if h : x ∈ Set.range e then gain4 h.choose else 0
  have onE (x) : v (e x) = gain4 x := by
    have H : e x ∈ Set.range e := ⟨x,rfl⟩
    rw [show v (e x) = _ from dite_eq_left H]
    exact congrArg gain4 (inj hB H.choose_spec)
  have off (x) (hx : x ∉ Set.range e) : v x = 0 := dite_eq_right hx
  have sumE (w : Four B → ℚ) (hw : ∀ x, x ∉ Set.range e → w x = 0) (i) :
      ∑ x, test4 i x * w x = ∑ x, test4 i x * w (e x) := by
    symm
    apply Fintype.sum_of_injective e (inj hB)
    · exact fun x hx => by rw [hw x hx,mul_zero]
    · exact fun x => by rw [show test4 i (e x) = _ from compat hB _ _]
  refine ⟨v,?_,?_,?_,?_⟩
  · intro w hw wa
    have H (i : Fin 15) : ∑ x, test4 (rows4 i) x * w (e x) = 0 := by
      rw [← sumE w (fun x hx => hw.zero _ (off x hx))]
      apply hw _ (row4 _)
      rw [sumE v off]
      simp only [onE,verified4]
    have z : (fun x => w (e x)) = 0 := by
      have h : w (e start4) = 0 := by simpa [e,start4,incl,put] using wa
      exact rigid4 _ H h
    funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hx; exact congrFun z y
    exact hw.zero _ (off x hx)
  · simpa [start4,e,incl,put,gain4,raw4,cofs,index4] using onE start4
  · simpa [end4,e,incl,put,gain4,raw4,cofs,index4] using onE end4
  intro i hi hj
  apply off
  rintro ⟨x,h⟩
  have hh : put x.2.2.2 = i := congrArg (fun y : Four B => y.2.2.2) h
  unfold put at hh
  split at hh
  · exact hi hh.symm
  exact hj hh.symm

theorem paddedAt (hB : 2 ≤ B) (k : ℕ) : Seed B (k+4) (k+1) (-8) := by
  classical
  obtain ⟨g,rig,start,stop,off⟩ := lifted hB
  let L := Fin k
  let a : Cube B L × Four B := (0,0,0,0,0)
  let b : Cube B L × Four B := (0,0,0,0,1)
  let v (x : Cube B L × Four B) := if x.1 = 0 then g x.2 else 0
  let i : Unit ⊕ Unit ⊕ Unit ⊕ Unit := Sum.inr (Sum.inr (Sum.inr ()))
  let F : Finset ((L × Unit) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) :=
    insert (Sum.inr i) (univ.image (Sum.inl : L × Unit → _))
  have card : F.card = k+1 := by
    unfold F
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective]
    simp [L]
  have hi : Sum.inr i ∈ F := mem_insert_self ..
  refine ⟨Cube B L × Four B,inferInstance,inferInstance,v,a,b,F,Sum.inr i,?_,card.ge,
    hi,by simp [a,b,digits_ne hB],?_,?_,?_,?_,?_⟩
  · change Fintype.card ((L × Unit) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) = k+4
    simp [L]
  · rintro (_|_|_|_|_) hl <;> first | rfl | exact (hl rfl).elim
  · simp [v,a,start]
  · simp [v,b,stop]
  · intro w hw wa
    have H := hw.right 0
    simp only [v,ite_true] at H
    have Z := rig _ H wa
    funext ⟨c,x⟩
    by_cases h : c = 0
    · subst c; exact congrFun Z x
    exact hw.zero _ (by simp [v,h])
  rintro ⟨c,x⟩ e xa xb
  by_cases h : c = 0
  · subst c
    have q (l : Unit ⊕ Unit ⊕ Unit ⊕ Unit) (hl : l ≠ i) : enc x l = enc ((0,0,0,0) : Four B) l :=
      e (.inr l) (by simp [F]; exact fun h => hl (Sum.inr.inj h))
    obtain ⟨x₁,x₂,x₃,x₄⟩ := x
    have h₁ : x₁ = 0 := q (.inl ()) (by decide)
    have h₂ : x₂ = 0 := q (.inr (.inl ())) (by decide)
    have h₃ : x₃ = 0 := q (.inr (.inr (.inl ()))) (by decide)
    subst x₁ x₂ x₃
    simp only [v,ite_true]
    exact off x₄ (by rintro rfl; exact xa rfl) (by rintro rfl; exact xb rfl)
  simp [v,h]

theorem padded (hB : 2 ≤ B) : Seed B 10 7 (-8) := paddedAt hB 6
#print axioms padded
end Eight
end GammaQ
