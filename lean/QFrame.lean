import QTables
/- Product coordinates and box rows, generalized from GammaDenseFrame.
   A digit test is either constant one or a singleton indicator. -/
noncomputable section
namespace GammaQ
open Finset
abbrev Cube (B : ℕ) (ι : Type) := ι → Fin B
variable {B : ℕ}
class Box (X : Type) (B : outParam ℕ) where
  Coord : Type
  finite : Fintype Coord
  bits : X ≃ Cube B Coord

abbrev Ix (X : Type) [Box X B] := Box.Coord X
instance (X : Type) [Box X B] : Fintype (Ix X) := Box.finite
abbrev enc {X : Type} [Box X B] : X ≃ Cube B (Ix X) := Box.bits

instance : Box (Fin B) B := ⟨Unit, inferInstance, (Equiv.funUnique _ _).symm⟩
instance {X Y : Type} [Box X B] [Box Y B] : Box (X × Y) B :=
  ⟨Ix X ⊕ Ix Y, inferInstance,
    (Equiv.prodCongr enc enc).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance {L X : Type} [Fintype L] [Box X B] : Box (L → X) B :=
  ⟨L × Ix X, inferInstance,
    (Equiv.arrowCongr (Equiv.refl _) enc).trans (Equiv.curry _ _ _).symm⟩

variable {X Y L : Type} [Box X B] [Box Y B] [Fintype L]


def Valid (f : Fin B → ℚ) := (∀ x, f x = 1) ∨ ∃ a, ∀ x, f x = if x = a then 1 else 0
def Row (r : X → ℚ) :=
  ∃ f : Ix X → Fin B → ℚ, (∀ i, Valid (f i)) ∧ ∀ x, r x = ∏ i, f i (enc x i)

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
  · exact .inr ⟨_,fun _ => rfl⟩
  · simp only [prod_boole,mem_univ,true_implies]
    simp only [← funext_iff,enc.injective.eq_iff]


lemma ones : Row (fun _ : X => (1:ℚ)) :=
  ⟨fun _ _ => 1, fun _ => .inl (fun _ => rfl), fun _ => by simp⟩

def test (r : Ix X → Fin (B+1)) (x : X) := ∏ i, (factor (r i) (enc x i) : ℚ)

lemma normalize {r : X → ℚ} (h : Row r) :
    ∃ (a : Ix X → Fin (B+1)) (c : ℚ), ∀ x, r x = c * test a x := by
  obtain ⟨f,v,e⟩ := h
  have one (i) : ∃ (t : Fin (B+1)) (c : ℚ), ∀ x, f i x = c * factor t x := by
    rcases v i with h|⟨a,h⟩
    · exact ⟨Fin.last B,-1,fun x => by simp [h,factor]⟩
    exact ⟨a.castSucc,1,fun x => by simp [h,eq_comm]⟩
  choose a c ha using one
  exact ⟨a,∏ i, c i,fun x => by simp only [e,ha,prod_mul_distrib,test]⟩

def boxTest (r : Ix X → Fin (B+1)) (x : X) : ℚ :=
  ∏ i, if r i = Fin.last B ∨ r i = (enc x i).castSucc then 1 else 0

lemma boxTest_row (r : Ix X → Fin (B+1)) : Row (boxTest r : X → ℚ) := by
  refine ⟨fun i x => if r i = Fin.last B ∨ r i = x.castSucc then 1 else 0,fun i => ?_,fun _ => rfl⟩
  cases h : r i using Fin.lastCases with
  | last => exact .inl (by simp [h])
  | cast a => exact .inr ⟨a,by simp [h,eq_comm]⟩

lemma all_rows {r : X → ℚ} (h : Row r) : ∃ t, r = boxTest t := by
  obtain ⟨f,v,e⟩ := h
  have digit (i) : ∃ t : Fin (B+1), ∀ x, f i x =
      if t = Fin.last B ∨ t = x.castSucc then 1 else 0 := by
    rcases v i with h|⟨a,h⟩
    · exact ⟨Fin.last B,by simp [h]⟩
    exact ⟨a.castSucc,by simp [h,eq_comm]⟩
  choose t ht using digit
  exact ⟨t,funext fun x => by simp only [e,ht,boxTest]⟩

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

def Rigid (v : X → ℚ) (a : X) := ∀ w, Keeps v w → w a = 0 → w = 0

def Seed (B k s : ℕ) (H : ℚ) :=
  ∃ (X : Type) (_ : Box X B) (_ : Fintype X) (v : X → ℚ) (a b : X)
    (F : Finset (Ix X)) (i : Ix X),
  Fintype.card (Ix X) = k ∧ s ≤ F.card ∧ i ∈ F ∧ a ≠ b ∧
  (∀ j, j ≠ i → enc a j = enc b j) ∧ v a = 1 ∧ v b = H ∧ Rigid v a ∧
  ∀ x, (∀ j, j ∉ F → enc x j = enc a j) → x ≠ a → x ≠ b → v x = 0

lemma Rigid.prop {v : X → ℚ} {a : X} (h : Rigid v a) (e : v a = 1)
    (w) (hw : Keeps v w) (x) : w x = w a * v x := by
  let z := fun y => w y - w a * v y
  have hz : Keeps v z := by
    intro r hr eq
    simp only [z,mul_sub,sum_sub_distrib,hw _ hr eq,mul_left_comm (r _) (w a),← mul_sum,eq,
      mul_zero,sub_zero]
  exact sub_eq_zero.mp (congrFun (h z hz (by simp [z,e])) x)

private lemma align {I J : Type} [Fintype I] [Fintype J] (h : Fintype.card I = Fintype.card J)
    {F : Finset I} {G : Finset J} {i j} (hi : i ∈ F) (hj : j ∈ G) (hs : F.card ≤ G.card) :
    ∃ e : I ≃ J, e i = j ∧ ∀ l ∈ F, e l ∈ G := by
  classical
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq hs
  let f : (↥F) ≃ (↥S) := Fintype.equivOfCardEq (by simp [card])
  let g : {x // x ∉ F} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,h,card])
  let p := ((Equiv.sumCompl (· ∈ F)).symm.trans (Equiv.sumCongr f g)).trans (Equiv.sumCompl (· ∈ S))
  have mem (x) (hx : x ∈ F) : p x ∈ G := by
    apply sub
    simp only [p,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hx,Equiv.sumCongr_apply,
      Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact (f ⟨x,hx⟩).property
  refine ⟨p.trans (Equiv.swap (p i) j),by simp,fun x hx => ?_⟩
  simp only [Equiv.trans_apply]
  by_cases a : p x = p i
  · simpa only [a,Equiv.swap_apply_left] using hj
  by_cases b : p x = j
  · rw [b,Equiv.swap_apply_right]
    exact mem i hi
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  exact mem _ hx


private lemma valid_perm {f : Fin B → ℚ} (h : Valid f) (p : Equiv.Perm (Fin B)) :
    Valid (f ∘ p) := by
  rcases h with h|⟨a,h⟩
  · exact .inl (fun x => h _)
  exact .inr ⟨p.symm a,by simp [h,Equiv.eq_symm_apply]⟩

omit [Fintype Y] in
lemma Seed.place {k s : ℕ} {H : ℚ} (h : Seed B k s H) (dim : Fintype.card (Ix X) = k)
    (a b : X) (F : Finset (Ix X)) (i : Ix X) (hi : i ∈ F) (size : F.card ≤ s)
    (ne : a ≠ b) (ab : ∀ l, l ≠ i → enc a l = enc b l) :
    ∃ v : X → ℚ, v a = 1 ∧ v b = H ∧ Rigid v a ∧
      ∀ x, (∀ j, j ∉ F → enc x j = enc a j) → x ≠ a → x ≠ b → v x = 0 := by
  classical
  obtain ⟨Y,byx,fy,v,u,z,G,j,dim',size',hj,uz,diff,V,W,rig,off⟩ := h
  obtain ⟨e,ei,em⟩ := align (dim.trans dim'.symm) hi hj (size.trans size')
  let p₀ (l : Ix Y) := Equiv.swap (enc a (e.symm l)) (enc u l)
  have dn : enc b i ≠ enc a i := fun t => ne (enc.injective (funext fun l =>
      if h : l = i then by rw [h,t] else ab l h))
  have dz : enc z j ≠ enc u j := fun t => uz (enc.injective (funext fun l =>
      if h : l = j then by rw [h,t] else diff l h))
  let p (l : Ix Y) := if l = j then (p₀ l).trans (Equiv.swap (p₀ j (enc b i)) (enc z j))
    else p₀ l
  have pa (l) : p l (enc a (e.symm l)) = enc u l := by
    have H (k) : p₀ k (enc a (e.symm k)) = enc u k := Equiv.swap_apply_left .. 
    unfold p
    split
    · subst l
      rw [Equiv.trans_apply,H,Equiv.swap_apply_of_ne_of_ne _ dz.symm]
      rw [← H, (p₀ j).injective.ne_iff,← ei,Equiv.symm_apply_apply]
      exact dn.symm
    exact H _
  let E : X ≃ Y := (((enc.trans (e.arrowCongr (Equiv.refl (Fin B)))).trans
    (Equiv.piCongrRight p)).trans enc.symm)
  have he (x : X) (l) : enc (E x) l = p l (enc x (e.symm l)) := by
    simp [E,Pi.map]
  have ea : E a = u := enc.injective (funext fun l => by rw [he,pa])
  have eo (x : X) (l) (q : enc x (e.symm l) = enc a (e.symm l)) :
      enc (E x) l = enc u l := by rw [he,q,← he,ea]
  have eb : E b = z := by
    have d (l) (hl : l ≠ j) : enc (E b) l = enc u l :=
      eo b l (ab _ (fun t => hl (by rw [← ei,← t,Equiv.apply_symm_apply]))).symm
    exact enc.injective (funext fun l => by
      by_cases hl : l = j
      · subst l
        rw [he,show e.symm j = i by rw [← ei,Equiv.symm_apply_apply]]
        simp [p]
      rw [d l hl,diff l hl])
  refine ⟨v ∘ E,by simpa [ea],by simpa [eb],?_,?_⟩
  · intro w hw wa
    have kw : Keeps v (w ∘ E.symm) := by
      intro r hr eq
      have hr' : Row (r ∘ E) := by
        obtain ⟨f,hf,ef⟩ := hr
        refine ⟨fun l => f (e l) ∘ p (e l),fun l => valid_perm (hf _) _,fun x => ?_⟩
        rw [Function.comp_apply,ef,← Equiv.prod_comp e]
        simp only [he,Equiv.symm_apply_apply,Function.comp_apply]
      rw [← Equiv.sum_comp E]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      exact hw _ hr' (by simpa only [Function.comp_apply] using (Equiv.sum_comp E
        (fun y => r y * v y)).trans eq)
    have z0 := rig _ kw (by simp [← ea,wa])
    exact funext fun x => by simpa using congrFun z0 (E x)
  · intro x hx xa xb
    apply off _ _ (by rw [← ea]; exact E.injective.ne xa) (by rw [← eb]; exact E.injective.ne xb)
    exact fun l hl => eo _ _ (hx _ fun h => hl (by simpa using em _ h))

end GammaQ
