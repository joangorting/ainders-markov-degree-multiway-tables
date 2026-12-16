import GammaBulk

/-! Product coordinates and the checkerboard change of basis. -/
noncomputable section
namespace Gamma.Dense
open Fiber75 Finset
class Box (X : Type) where
  Coord : Type
  finite : Fintype Coord
  bits : X ≃ Cube Coord

abbrev Ix (X : Type) [Box X] := Box.Coord X
instance (X : Type) [Box X] : Fintype (Ix X) := Box.finite
abbrev enc {X : Type} [Box X] : X ≃ Cube (Ix X) := Box.bits

instance : Box Bit := ⟨Unit, inferInstance, (Equiv.funUnique _ _).symm⟩
instance {X Y : Type} [Box X] [Box Y] : Box (X × Y) :=
  ⟨Ix X ⊕ Ix Y, inferInstance,
    (Equiv.prodCongr enc enc).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance {L X : Type} [Fintype L] [Box X] : Box (L → X) :=
  ⟨L × Ix X, inferInstance,
    (Equiv.arrowCongr (Equiv.refl _) enc).trans (Equiv.curry _ _ _).symm⟩

variable {X Y L : Type} [Box X] [Box Y] [Fintype L]

def Valid (f : Bit → ℚ) := f 0 = 0 ∨ f 1 = 0 ∨ f 0 + f 1 = 0
def Row (r : X → ℚ) :=
  ∃ f : Ix X → Bit → ℚ, (∀ i, Valid (f i)) ∧ ∀ x, r x = ∏ i, f i (enc x i)

lemma Row.pair {r : X → ℚ} {s : Y → ℚ} (h : Row r) (g : Row s) :
    Row (fun p : X × Y => r p.1 * s p.2) := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨k,hk,ek⟩ := g
  refine ⟨Sum.elim f k,Sum.rec hf hk,fun x => ?_⟩
  simp only [ef,ek]
  erw [Fintype.prod_sum_type (α₁ := Ix X) (α₂ := Ix Y)]
  rfl

lemma Row.pi {r : L → X → ℚ} (h : ∀ i, Row (r i)) :
    Row (fun x : L → X => ∏ i, r i (x i)) := by
  choose f hf ef using h
  refine ⟨fun i => f i.1 i.2,fun i => hf _ _, fun x => ?_⟩
  simp only [ef]
  erw [Fintype.prod_prod_type (α₁ := L) (α₂ := Ix X)]
  rfl

lemma point [DecidableEq X] (a : X) : Row (fun x => if x = a then 1 else 0) := by
  refine ⟨fun i t => if t = enc a i then 1 else 0,fun i => ?_,fun x => ?_⟩
  · simp only [Valid]
    generalize enc a i = b
    fin_cases b <;> decide
  · simp only [prod_boole,mem_univ,true_implies]
    simp only [← funext_iff,enc.injective.eq_iff]

def sign (b : Bit) : ℚ := if b = 0 then 1 else -1
def parity (x : X) := ∏ i, sign (enc x i)
lemma parity_row : Row (parity (X := X)) := ⟨fun _ => sign,fun _ => by norm_num [Valid,sign],fun _ => rfl⟩
lemma parity_sq (x : X) : parity x * parity x = 1 := by
  unfold parity
  rw [← prod_mul_distrib]
  exact prod_eq_one fun i _ => (show ∀ b, sign b * sign b = 1 by intro b; fin_cases b <;> norm_num [sign]) _

def test (r : Ix X → T) (x : X) := coeff r (enc x) * parity x

lemma test_row (r : Ix X → T) : Row (test r : X → ℚ) := by
  refine ⟨fun i b => binFactor (r i) b * sign b,fun i => ?_,fun x => ?_⟩
  · simp only [Valid]
    generalize r i = t
    fin_cases t <;> norm_num [binFactor,sign]
  · simp only [test,coeff,parity,prod_mul_distrib]

lemma normalize {r : X → ℚ} (h : Row r) :
    ∃ (a : Ix X → T) (c : ℚ), ∀ x, r x = c * test a x := by
  obtain ⟨f,v,e⟩ := h
  have one (i) : ∃ (t : T) (c : ℚ), ∀ b, f i b = c * ((binFactor t b : ℚ) * sign b) := by
    rcases v i with h|h|h
    · exact ⟨1,-f i 1,by intro b; fin_cases b <;> norm_num [binFactor,sign,h]⟩
    · exact ⟨0,f i 0,by intro b; fin_cases b <;> norm_num [binFactor,sign,h]⟩
    exact ⟨2,-f i 0,by intro b; fin_cases b <;> norm_num [binFactor,sign]; linarith⟩
  choose a c ha using one
  exact ⟨a,∏ i, c i,fun x => by simp only [e,ha,prod_mul_distrib,test,coeff,parity]⟩

variable [Fintype X] [Fintype Y]

def Keeps (v w : X → ℚ) := ∀ r, Row r → (∑ x, r x * v x) = 0 → (∑ x, r x * w x) = 0

lemma Keeps.zero {v w : X → ℚ} (h : Keeps v w) (a : X) (e : v a = 0) : w a = 0 := by
  classical
  simpa [ite_mul] using h _ (point a) (by simp [ite_mul,e])

lemma Keeps.left {v w : X × Y → ℚ} (h : Keeps v w) (b : Y) :
    Keeps (fun x => v (x,b)) (fun x => w (x,b)) := by
  classical
  intro r hr eq
  simpa [Fintype.sum_prod_type,mul_ite,ite_mul] using
    h _ (hr.pair (point b)) (by simp [Fintype.sum_prod_type,mul_ite,ite_mul,eq])

lemma Keeps.right {v w : X × Y → ℚ} (h : Keeps v w) (a : X) :
    Keeps (fun y => v (a,y)) (fun y => w (a,y)) := by
  classical
  intro r hr eq
  simpa [Fintype.sum_prod_type,ite_mul] using
    h _ ((point a).pair hr) (by simp [Fintype.sum_prod_type,ite_mul,eq])

def Edge (a b : X) := ∀ v w : X → ℚ, Keeps v w → v a = v b → w a = w b
lemma Edge.symm {a b : X} (h : Edge a b) : Edge b a := fun v w g e => (h v w g e.symm).symm
lemma Edge.left {a b : X} (h : Edge a b) (y : Y) : Edge (a,y) (b,y) :=
  fun _ _ g => h _ _ (g.left y)
lemma Edge.right {a b : X} (h : Edge a b) (y : Y) : Edge (y,a) (y,b) :=
  fun _ _ g => h _ _ (g.right y)
lemma bitEdge (a b : Bit) : Edge a b := by
  intro v w h e
  have R : Row sign := ⟨fun _ => sign,fun _ => by norm_num [Valid,sign],fun _ => by erw [Fintype.prod_unique (ι := Unit)]; rfl⟩
  have h' := h _ R
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two,sign] at h' e ⊢ <;> grind

variable [DecidableEq L]
lemma Edge.atSlot {x y : L → X} (l : L) (h : Edge (x l) (y l))
    (eq : ∀ i, i ≠ l → x i = y i) : Edge x y := by
  classical
  intro v w hw hv
  let ins (a : X) := Function.update x l a
  have kh : Keeps (v ∘ ins) (w ∘ ins) := by
    intro r hr er
    let s (i : L) (a : X) := if i = l then r a else if a = x i then (1:ℚ) else 0
    have hs (i) : Row (s i) := by
      by_cases e : i = l
      · simpa [s,e] using hr
      simpa [s,e] using point (x i)
    have E (u : (L → X) → ℚ) : ∑ a, r a * (u ∘ ins) a = ∑ z : L → X, (∏ i, s i (z i)) * u z := by
      apply Fintype.sum_of_injective ins (fun a b e => by simpa [ins] using congrFun e l)
      · intro z hz
        obtain ⟨i,hi,ne⟩ : ∃ i, i ≠ l ∧ z i ≠ x i := by
          by_contra! hq
          exact hz ⟨z l,funext fun i => by by_cases e : i = l <;> simp [ins,e,hq]⟩
        rw [prod_eq_zero (mem_univ i) (by simp [s,hi,ne]),zero_mul]
      · intro a
        rw [prod_eq_single_of_mem l (mem_univ _) (fun i _ hi => by simp [s,hi,ins])]
        simp [s,ins]
    rw [E]
    exact hw _ (Row.pi hs) ((E _).symm.trans er)
  have ex : ins (x l) = x := Function.update_eq_self _ _
  have ey : ins (y l) = y := funext fun i => by by_cases e : i = l <;> simp [ins,e,eq]
  simpa only [Function.comp_apply,ex,ey] using h _ _ kh (by simpa only [Function.comp_apply,ex,ey] using hv)

end Gamma.Dense
