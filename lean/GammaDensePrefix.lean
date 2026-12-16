import GammaDenseLabels
import GammaDenseInterp

/-! Interpolate each tagged slice. Reading the entire prefix cube suffices
because every other nonzero tag gives a singleton zero. -/
noncomputable section
namespace Gamma.Dense
open Bulk Finset
variable {u r d n H : ℕ}

abbrev Prefix (u r d n : ℕ) := Q r × Layer u r d n
def Ports (v : Layer u r d n → ℚ) (H : ℕ) :=
  ∀ l (x : Site u r d (n := n) l), Good x → v (pos l x 0 1) = H * v (pos l x 0 0)
def Circuit (v : Layer u r d n → ℚ) (a : Layer u r d n) (H : ℕ) :=
  ∀ w, Keeps v w → Ports w H → w a = 0 → w = 0

def Tags (v : Q r → Letter u r → ℚ) (H : ℕ) := ∀ t, t ≠ 0 →
  v t (mark t 0 0) = 1 ∧ v t (mark t 0 1) = H ∧ Rigid (v t) (mark t 0 0) ∧
  ∀ s, s ≠ t → ∀ b, v t (mark s 0 b) = 0

lemma tags (seed : Seed (u+(r+3)) (r+3) H) :
    ∃ V : Q r → Letter u r → ℚ, Tags V H := by
  let I := Fin r × Unit ⊕ (Unit ⊕ Unit) ⊕ Unit
  let F : Finset (Fin u × Unit ⊕ I) := univ.image Sum.inr
  let i : Fin u × Unit ⊕ I := Sum.inr (Sum.inr (Sum.inr ()))
  have hi : i ∈ F := by simp [i,F]
  have size : F.card ≤ r+3 := by
    rw [show F = univ.image (Sum.inr : I → Fin u × Unit ⊕ I) from rfl,
      card_image_of_injective _ Sum.inr_injective]
    simp [I]
  have dim : Fintype.card (Ix (Letter u r)) = u+(r+3) := by
    change Fintype.card (Fin u × Unit ⊕ I) = _
    simp [I]
  have h (t : Q r) := seed.place dim (mark t 0 0) (mark t 0 1) F i hi size
    (by simp [mark]) (by rintro (j|j|j|⟨⟩) e <;> first | rfl | exact (e rfl).elim)
  choose V hv using h
  refine ⟨V,fun t _ => ⟨(hv t).1,(hv t).2.1,(hv t).2.2.1,fun s ne b => ?_⟩⟩
  apply (hv t).2.2.2 _ _ (by simp [mark,ne]) (by simp [mark,ne])
  rintro (j|j) hj
  · rfl
  exact (hj (show Sum.inr j ∈ F by simp [F])).elim

def outside (u r : ℕ) : Set (Letter u r) := {x | x.1 = 0}
def scale (t : Q r) : ℚ := -(parity (0 : Q r) * parity t)
lemma scale_ne (t : Q r) : scale t ≠ 0 := by
  have nz (x : Q r) : parity x ≠ 0 := fun h => by simpa [h] using parity_sq x
  exact neg_ne_zero.mpr (mul_ne_zero (nz _) (nz _))

def boundary (v : Layer u r d n → ℚ) (t : Q r) (b : Bit) (w : Q d)
    (l : Fin n) (c : Ctx l (Letter u r)) : ℚ := by
  classical
  exact if ∀ i, (c i).1 ≠ 0 then scale t * v (pos l (b,w,t,c) 0 0) else 0

lemma sparse (v : Layer u r d n → ℚ) (t : Q r) (b : Bit) (w : Q d) :
    ∀ l c, (∃ i, c i ∈ outside u r) → boundary v t b w l c = 0 := by
  rintro l c ⟨i,hi⟩
  unfold boundary
  split
  · rename_i h; exact (h i hi).elim
  rfl

def build (V : Q r → Letter u r → ℚ) (v : Layer u r d n → ℚ) (p : Prefix u r d n) :=
  if p.1 = 0 then v p.2 else interp (V p.1) (boundary v p.1 p.2.1 p.2.2.1) p.2.2.2
@[simp] lemma build_zero (V : Q r → Letter u r → ℚ) (v : Layer u r d n → ℚ) (z) :
    build V v (0,z) = v z := by simp [build]

lemma build_port {V : Q r → Letter u r → ℚ} (hv : Tags V H)
    {v : Layer u r d n → ℚ} (hp : Ports v H)
    (t : Q r) (ht : t ≠ 0) (l : Fin n) (x : Site u r d l) (hx : Good x) (b : Bit) :
    build V v (t,pos l x 0 b) =
      if t = x.2.2.1 then scale t * v (pos l x 0 b) else 0 := by
  let z := fill l (mark x.2.2.1 0 b) x.2.2.2
  have e : z l ∈ outside u r := by rw [show z l = _ from fill_at ..]; rfl
  change (if t = 0 then _ else interp (V t) (boundary v t x.1 x.2.1) z) = _
  rw [ite_eq_right ht,readAt _ _ _ (sparse v t x.1 x.2.1) z l e]
  unfold z
  rw [fill_at,drop_fill]
  split <;> rename_i eq
  · subst t
    unfold boundary
    rw [ite_eq_left hx.2]
    fin_cases b
    · erw [(hv _ hx.1).1,one_mul]; rfl
    erw [(hv _ hx.1).2.1,hp _ x hx]; change (H:ℚ) * (scale _ * v (pos l x 0 0)) = _
    ring
  rw [(hv _ ht).2.2.2 _ (Ne.symm eq),zero_mul]

lemma readPrefix {V : Q r → Letter u r → ℚ} (hv : Tags V H)
    {v : Layer u r d n → ℚ} (hp : Ports v H) {w} (hw : Keeps (build V v) w)
    (l : Fin n) (x : Site u r d l) (hx : Good x) (b : Bit) :
    w (x.2.2.1,pos l x 0 b) = scale x.2.2.1 * w (0,pos l x 0 b) := by
  classical
  let z := pos l x 0 b
  let t := x.2.2.1
  have ne : t ≠ 0 := hx.1
  have sum2 (f : Prefix u r d n → ℚ) (hf : ∀ i, i ≠ 0 → i ≠ t → f (i,z) = 0) :
      ∑ i, parity i * f (i,z) = parity (0 : Q r) * f (0,z) + parity t * f (t,z) := by
    rw [← sum_subset (subset_univ ({0,t} : Finset (Q r))) (by
      intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      rw [hf _ hi.1 hi.2,mul_zero]),sum_pair ne.symm]
  have off (i) (hi : i ≠ 0) (it : i ≠ t) : build V v (i,z) = 0 := by
    rw [build_port hv hp _ hi l x hx b,ite_eq_right it]
  have K := (hw.left z) _ parity_row
  change (∑ i, parity i * build V v (i,z)) = 0 → (∑ i, parity i * w (i,z)) = 0 at K
  rw [sum2 _ off,sum2 _ (fun i hi it => hw.zero _ (off i hi it)),build_zero,
      build_port hv hp _ ne l x hx b,ite_eq_left (show t = x.2.2.1 from rfl)] at K
  have h : parity (0 : Q r) * w (0,z) + parity t * w (t,z) = 0 := by
    apply K
    change parity (0 : Q r) * v z + parity t * (scale t * v z) = 0
    unfold scale
    linear_combination -(parity (0 : Q r) * v z) * parity_sq t
  change w (t,z) = scale t * w (0,z)
  unfold scale
  linear_combination parity t * h - w (t,z) * parity_sq t

lemma complete {V : Q r → Letter u r → ℚ} (hv : Tags V H)
    {v : Layer u r d n → ℚ} (hp : Ports v H) {a} (rig : Circuit v a H) :
    Rigid (build V v) (0,a) := by
  classical
  intro w hw wa
  let W z := w (0,z)
  have sw (t : Q r) (ht : t ≠ 0) (b : Bit) (y : Q d) :
      ∃ g : ∀ l : Fin n, Ctx l (Letter u r) → ℚ,
        (∀ l c, (∃ i, c i ∈ outside u r) → g l c = 0) ∧
        ∀ x, w (t,b,y,x) = interp (V t) g x := by
    have e := (((hw.right t).right b).right y)
    simp only [build,ite_eq_right ht] at e
    obtain ⟨g,sg,eg⟩ := (hv t ht).2.2.1.bulk (hv t ht).1 (outside u r) rfl _
      (sparse v t b y) _ e
    exact ⟨g,sg,congrFun eg⟩
  have A (t : Q r) (ht : t ≠ 0) (b : Bit) (y : Q d)
      (g : ∀ l : Fin n, Ctx l (Letter u r) → ℚ)
      (sg : ∀ l c, (∃ i, c i ∈ outside u r) → g l c = 0)
      (eg : ∀ x, w (t,b,y,x) = interp (V t) g x)
      (l : Fin n) (c : Ctx l (Letter u r)) (hc : ∀ i, (c i).1 ≠ 0) (j : Bit) :
      V t (mark t 0 j) * g l c = scale t * W (pos l (b,y,t,c) 0 j) := by
    have E := readPrefix hv hp hw l (b,y,t,c) ⟨ht,hc⟩ j
    let x := fill l (mark t 0 j) c
    change w (t,b,y,x) = _ at E
    rw [eg,readAt _ _ _ sg x l (by unfold x; rw [fill_at]; rfl)] at E
    simpa only [x,fill_at,drop_fill] using E
  have pw : Ports W H := by
    rintro l ⟨b,y,t,c⟩ ⟨ht,hc⟩
    obtain ⟨g,sg,eg⟩ := sw t ht b y
    have B := A t ht b y g sg eg l c hc
    apply mul_left_cancel₀ (scale_ne t)
    rw [← B 1,mul_left_comm,← B 0,(hv _ ht).1,(hv _ ht).2.1,one_mul]
  have kw : Keeps v W := by simpa only [build_zero] using hw.right 0
  have wz := rig W kw pw wa
  funext ⟨t,b,y,x⟩
  by_cases ht : t = 0
  · subst t; exact congrFun wz _
  obtain ⟨g,sg,eg⟩ := sw t ht b y
  have gz (l c) : g l c = 0 := by
    by_cases hc : ∀ i, (c i).1 ≠ 0
    · simpa only [(hv _ ht).1,one_mul,wz,Pi.zero_apply,mul_zero] using A t ht b y g sg eg l c hc 0
    push Not at hc
    exact sg l c hc
  rw [eg]
  simp [interp,gz]
end Gamma.Dense
