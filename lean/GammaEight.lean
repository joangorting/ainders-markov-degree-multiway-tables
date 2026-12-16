import GammaDenseSeed

/-! Adapted from Math Lab, GammaDenseFour.lean (Rocket Gamma).
Four-bit gain-8 seed by ternary relabeling, verified directly. The row numbers and binary entries are in lexicographic order. -/
noncomputable section
namespace Gamma.Dense.Eight
open Fiber75 Finset
abbrev Four := Bit × Bit × Bit × Bit
def index4 (x : Four) : ℕ := 8*x.1.val + 4*x.2.1.val + 2*x.2.2.1.val + x.2.2.2.val
def cofs : Fin 16 → ℤ := ![1,-8,-1,5,-1,6,0,-5,0,2,1,-3,2,-2,-1,5]
def raw4 (x : Four) : ℤ := cofs ⟨index4 x % 16, Nat.mod_lt _ (by decide)⟩
def cb4 (x : Four) : ℚ := sign x.1 * (sign x.2.1 * (sign x.2.2.1 * sign x.2.2.2))
def gain4 (x : Four) : ℚ := cb4 x * raw4 x
def digit (i : ℕ) : T := ⟨i % 3,Nat.mod_lt _ (by decide)⟩
def factor4 (i : ℕ) (x : Bit) : ℚ := binFactor (digit i) x * sign x
def test4 (i : ℕ) (x : Four) :=
  factor4 (i/27) x.1 * (factor4 (i/9) x.2.1 * (factor4 (i/3) x.2.2.1 * factor4 i x.2.2.2))
lemma row4 (i : ℕ) : Row (test4 i) := by
  have one (j) : Row (factor4 j) := by
    refine ⟨fun _ => factor4 j,fun _ => ?_,fun _ => by erw [Fintype.prod_unique (ι := Unit)]; rfl⟩
    simp only [Valid,factor4]
    generalize digit j = t
    fin_cases t <;> norm_num [binFactor,sign]
  exact (one _).pair ((one _).pair ((one _).pair (one _)))
def rows4 : Fin 15 → ℕ := ![48,6,22,38,46,67,27,12,17,35,18,69,74,79,57]

set_option maxHeartbeats 6000000 in
lemma verified4 (i : Fin 15) : ∑ x, test4 (rows4 i) x * gain4 x = 0 := by
  fin_cases i <;>
    norm_num [rows4,Fintype.sum_prod_type,Fin.sum_univ_two,test4,factor4,binFactor,digit,
      gain4,cb4,sign,raw4,cofs,index4,Fin.reduceFinMk]

def start4 : Four := (0,0,0,0)
def end4 : Four := (0,0,0,1)

set_option maxHeartbeats 6000000 in
lemma rigid4 : Rigid gain4 start4 := by
  intro w hw h
  have e (i) := hw _ (row4 _) (verified4 i)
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
  norm_num [start4,rows4,Fintype.sum_prod_type,Fin.sum_univ_two,test4,factor4,binFactor,digit,sign] at h e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14
  funext ⟨a,b,c,d⟩
  change w (a,b,c,d) = 0
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num <;> linarith

lemma padded (k s : ℕ) (hk : 4 ≤ k) (hs : s ≤ k-3) : Seed k s 8 := by
  classical
  let L := Fin (k-4)
  let a := ((0 : Cube L),start4)
  let b := ((0 : Cube L),end4)
  let v (x : Cube L × Four) := if x.1 = 0 then gain4 x.2 else 0
  let i : Unit ⊕ Unit ⊕ Unit ⊕ Unit := Sum.inr (Sum.inr (Sum.inr ()))
  let F : Finset ((L × Unit) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) :=
    insert (Sum.inr i) (univ.image (Sum.inl : L × Unit → _))
  have card : F.card = 1 + (k-4) := by
    unfold F
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inl_injective]
    simp [L,add_comm]
  have hi : Sum.inr i ∈ F := mem_insert_self ..
  refine ⟨Cube L × Four,inferInstance,inferInstance,v,a,b,F,Sum.inr i,?_,by omega,
    hi,fun h => (by decide : start4 ≠ end4) (congrArg Prod.snd h),?_,?_,?_,?_,?_⟩
  · change Fintype.card ((L × Unit) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) = k
    simp [L]; omega
  · rintro (l|l) hl
    · rfl
    rcases l with _|_|_|_
    · rfl
    · rfl
    · rfl
    exact (hl rfl).elim
  · norm_num [a,v,start4,gain4,cb4,sign,raw4,cofs,index4,Fin.reduceFinMk]
  · norm_num [b,v,end4,gain4,cb4,sign,raw4,cofs,index4,Fin.reduceFinMk]
  · intro w hw wa
    have H := hw.right 0
    simp only [v,ite_true] at H
    have Z := rigid4 _ H wa
    funext ⟨c,x⟩
    by_cases h : c = 0
    · subst c; exact congrFun Z x
    exact hw.zero _ (by simp [v,h])
  · rintro ⟨c,x⟩ e xa xb
    by_cases h : c = 0
    · subst c
      have q (l : Unit ⊕ Unit ⊕ Unit ⊕ Unit) (hl : l ≠ i) : enc x l = enc start4 l :=
        e (.inr l) (by simp [F]; exact fun h => hl (Sum.inr.inj h))
      obtain ⟨x₁,x₂,x₃,x₄⟩ := x
      have h₁ : x₁ = 0 := q (.inl ()) (by decide)
      have h₂ : x₂ = 0 := q (.inr (.inl ())) (by decide)
      have h₃ : x₃ = 0 := q (.inr (.inr (.inl ()))) (by decide)
      subst x₁ x₂ x₃
      fin_cases x₄
      · exact (xa rfl).elim
      exact (xb rfl).elim
    simp [v,h]
#print axioms padded
end Gamma.Dense.Eight
