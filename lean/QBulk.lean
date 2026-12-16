import QTensor
import QSeed
/- The tagged tensor layers and two full prefix readings per context. -/
noncomputable section
namespace GammaQ
open Bulk Finset
abbrev Q (B j : ℕ) := Cube B (Fin j)
abbrev Help (B : ℕ) := (Fin B × Fin B) × (Fin B × Fin B) × Fin B
abbrev Letter (B u r : ℕ) := Q B u × Q B r × Help B × Fin B
abbrev Layer (B u r d n : ℕ) := Fin B × Q B d × (Fin n → Letter B u r)
abbrev Site (B u r d : ℕ) {n : ℕ} (l : Fin n) :=
  Fin B × Q B d × Q B r × Ctx l (Letter B u r)
abbrev Prefix (B u r d n : ℕ) := Q B r × Layer B u r d n
variable {B u r d n : ℕ} {l : Fin n} {H : ℚ}

def fill {X : Type} (l : Fin n) (x : X) (c : Ctx l X) := (Equiv.funSplitAt l X).symm (x,c)
@[simp] lemma fill_at {X : Type} (l : Fin n) (x : X) (c : Ctx l X) : fill l x c l = x :=
  congrArg Prod.fst ((Equiv.funSplitAt l X).apply_symm_apply (x,c))
@[simp] lemma drop_fill {X : Type} (l : Fin n) (x : X) (c : Ctx l X) : drop (fill l x c) l = c :=
  congrArg Prod.snd ((Equiv.funSplitAt l X).apply_symm_apply (x,c))
lemma fill_ne {X : Type} (x : X) (c : Ctx l X) {i : Fin n} (hi : i ≠ l) :
    fill l x c i = c ⟨i,hi⟩ := congrFun (drop_fill ..) ⟨i,hi⟩
@[simp] lemma fill_drop {X : Type} (x : Fin n → X) (l) : fill l (x l) (drop x l) = x :=
  (Equiv.funSplitAt l X).symm_apply_apply x

variable [NeZero B]
def mark (t : Q B r) (h : Help B) (b : Fin B) : Letter B u r := (0,t,h,b)
def pos (l : Fin n) (x : Site B u r d l) (h : Help B) (b : Fin B) : Layer B u r d n :=
  (x.1,x.2.1,fill l (mark x.2.2.1 h b) x.2.2.2)
def Good (x : Site B u r d l) := x.2.2.1 ≠ 0 ∧ ∀ i, (x.2.2.2 i).1 ≠ 0


lemma sameSlot {k : Fin n} {x : Site B u r d l} {y : Site B u r d k}
    {h h' b b'} (hy : Good y) (e : pos l x h b = pos k y h' b') : l = k := by
  by_contra ne
  have E := congrArg (fun z : Layer B u r d n => (z.2.2 l).1) e
  simp only [pos,fill_at,mark,fill_ne _ _ ne] at E
  exact hy.2 ⟨l,ne⟩ E.symm

lemma sameSite {x y : Site B u r d l} {h h' b b'} (e : pos l x h b = pos l y h' b') :
    x = y ∧ h = h' ∧ b = b' := by
  have w := congrArg (fun z : Layer B u r d n => z.2.2) e
  have a := congrFun w l
  have c := congrArg (fun z => Bulk.drop z l) w
  simp only [pos,fill_at,drop_fill,mark,Prod.mk.injEq,true_and] at a c
  exact ⟨Prod.ext (congrArg (fun z : Layer B u r d n => z.1) e) (Prod.ext (congrArg (fun z : Layer B u r d n => z.2.1) e)
    (Prod.ext a.1 c)),a.2⟩
def Ports (v : Layer B u r d n → ℚ) (H : ℚ) :=
  ∀ l (x : Site B u r d (n := n) l), Good x → v (pos l x 0 1) = H * v (pos l x 0 0)
def Circuit (v : Layer B u r d n → ℚ) (a : Layer B u r d n) (H : ℚ) :=
  ∀ w, Keeps v w → Ports w H → w a = 0 → w = 0

def Tags (v : Q B r → Letter B u r → ℚ) (H : ℚ) := ∀ t, t ≠ 0 →
  v t (mark t 0 0) = 1 ∧ v t (mark t 0 1) = H ∧ Rigid (v t) (mark t 0 0) ∧
  ∀ s, s ≠ t → ∀ b, v t (mark s 0 b) = 0

lemma tags (hB : 2 ≤ B) (seed : Seed B (u+(r+6)) (r+6) H) :
    ∃ V : Q B r → Letter B u r → ℚ, Tags V H := by
  classical
  let I := Fin r × Unit ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ Unit) ⊕ Unit
  let F : Finset (Fin u × Unit ⊕ I) := univ.image Sum.inr
  let i : Fin u × Unit ⊕ I := Sum.inr (Sum.inr (Sum.inr ()))
  have hi : i ∈ F := by simp [i,F]
  have size : F.card ≤ r+6 := by
    rw [show F = univ.image (Sum.inr : I → Fin u × Unit ⊕ I) from rfl,
      card_image_of_injective _ Sum.inr_injective]
    simp [I]
  have dim : Fintype.card (Ix (Letter B u r)) = u+(r+6) := by
    change Fintype.card (Fin u × Unit ⊕ I) = _
    simp [I]
  have h (t : Q B r) := seed.place dim (mark t 0 0) (mark t 0 1) F i hi size
    (by simp [mark,digits_ne hB]) (by rintro (j|j|j|⟨⟩) e <;> first | rfl | exact (e rfl).elim)
  choose V hv using h
  refine ⟨V,fun t _ => ⟨(hv t).1,(hv t).2.1,(hv t).2.2.1,fun s ne b => ?_⟩⟩
  apply (hv t).2.2.2 _ _ (by simp [mark,ne]) (by simp [mark,ne])
  rintro (j|j) hj
  · rfl
  exact (hj (show Sum.inr j ∈ F by simp [F])).elim

def outside (B u r : ℕ) [NeZero B] : Set (Letter B u r) := {x | x.1 = 0}

def scale (_ : Q B r) : ℚ := -1
omit [NeZero B] in
lemma scale_ne (t : Q B r) : scale t ≠ 0 := by norm_num [scale]

def boundary (v : Layer B u r d n → ℚ) (t : Q B r) (b : Fin B) (w : Q B d)
    (l : Fin n) (c : Ctx l (Letter B u r)) : ℚ := by
  classical
  exact if ∀ i, (c i).1 ≠ 0 then scale t * v (pos l (b,w,t,c) 0 0) else 0

lemma sparse (v : Layer B u r d n → ℚ) (t : Q B r) (b : Fin B) (w : Q B d) :
    ∀ l c, (∃ i, c i ∈ outside B u r) → boundary v t b w l c = 0 := by
  rintro l c ⟨i,hi⟩
  unfold boundary
  split
  · rename_i h; exact (h i hi).elim
  rfl

def build (V : Q B r → Letter B u r → ℚ) (v : Layer B u r d n → ℚ) (p : Prefix B u r d n) :=
  if p.1 = 0 then v p.2 else interp (V p.1) (boundary v p.1 p.2.1 p.2.2.1) p.2.2.2
@[simp] lemma build_zero (V : Q B r → Letter B u r → ℚ) (v : Layer B u r d n → ℚ) (z) :
    build V v (0,z) = v z := by simp [build]

lemma build_port {V : Q B r → Letter B u r → ℚ} (hv : Tags V H)
    {v : Layer B u r d n → ℚ} (hp : Ports v H)
    (t : Q B r) (ht : t ≠ 0) (l : Fin n) (x : Site B u r d l) (hx : Good x) (b : Fin B) (hb : b = 0 ∨ b = 1) :
    build V v (t,pos l x 0 b) =
      if t = x.2.2.1 then scale t * v (pos l x 0 b) else 0 := by
  let z := fill l (mark x.2.2.1 0 b) x.2.2.2
  have e : z l ∈ outside B u r := by rw [show z l = _ from fill_at ..]; rfl
  change (if t = 0 then _ else interp (V t) (boundary v t x.1 x.2.1) z) = _
  rw [ite_eq_right ht,readAt _ _ _ (sparse v t x.1 x.2.1) z l e]
  unfold z
  rw [fill_at,drop_fill]
  split <;> rename_i eq
  · subst t
    unfold boundary
    rw [ite_eq_left hx.2]
    rcases hb with rfl|rfl
    · erw [(hv _ hx.1).1,one_mul]
    erw [(hv _ hx.1).2.1,hp _ x hx]; change (H:ℚ) * (scale _ * v (pos l x 0 0)) = _
    ring
  rw [(hv _ ht).2.2.2 _ (Ne.symm eq),zero_mul]

lemma readPrefix {V : Q B r → Letter B u r → ℚ} (hv : Tags V H)
    {v : Layer B u r d n → ℚ} (hp : Ports v H) {w} (hw : Keeps (build V v) w)
    (l : Fin n) (x : Site B u r d l) (hx : Good x) (b : Fin B) (hb : b = 0 ∨ b = 1) :
    w (x.2.2.1,pos l x 0 b) = scale x.2.2.1 * w (0,pos l x 0 b) := by
  classical
  let z := pos l x 0 b
  let t := x.2.2.1
  have ne : t ≠ 0 := hx.1
  have sum2 (f : Prefix B u r d n → ℚ) (hf : ∀ i, i ≠ 0 → i ≠ t → f (i,z) = 0) :
      ∑ i, (1:ℚ) * f (i,z) = 1 * f (0,z) + 1 * f (t,z) := by
    rw [← sum_subset (subset_univ ({0,t} : Finset (Q B r))) (by
      intro i _ hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      rw [hf _ hi.1 hi.2,mul_zero]),sum_pair ne.symm]
  have off (i) (hi : i ≠ 0) (it : i ≠ t) : build V v (i,z) = 0 := by
    rw [build_port hv hp _ hi l x hx b hb,ite_eq_right it]
  have K := (hw.left z) _ ones
  change (∑ i, (1:ℚ) * build V v (i,z)) = 0 → (∑ i, (1:ℚ) * w (i,z)) = 0 at K
  rw [sum2 _ off,sum2 _ (fun i hi it => hw.zero _ (off i hi it)),build_zero,
      build_port hv hp _ ne l x hx b hb,ite_eq_left (show t = x.2.2.1 from rfl)] at K
  have h : (1:ℚ) * w (0,z) + 1 * w (t,z) = 0 := by
    apply K
    change 1 * v z + 1 * (scale t * v z) = 0
    simp [scale]
  change w (t,z) = scale t * w (0,z)
  unfold scale
  linarith

lemma complete {V : Q B r → Letter B u r → ℚ} (hv : Tags V H)
    {v : Layer B u r d n → ℚ} (hp : Ports v H) {a} (rig : Circuit v a H) :
    Rigid (build V v) (0,a) := by
  classical
  intro w hw wa
  let W z := w (0,z)
  have sw (t : Q B r) (ht : t ≠ 0) (b : Fin B) (y : Q B d) :
      ∃ g : ∀ l : Fin n, Ctx l (Letter B u r) → ℚ,
        (∀ l c, (∃ i, c i ∈ outside B u r) → g l c = 0) ∧
        ∀ x, w (t,b,y,x) = interp (V t) g x := by
    have e := (((hw.right t).right b).right y)
    simp only [build,ite_eq_right ht] at e
    obtain ⟨g,sg,eg⟩ := (hv t ht).2.2.1.bulk (hv t ht).1 (outside B u r) rfl _
      (sparse v t b y) _ e
    exact ⟨g,sg,congrFun eg⟩
  have A (t : Q B r) (ht : t ≠ 0) (b : Fin B) (y : Q B d)
      (g : ∀ l : Fin n, Ctx l (Letter B u r) → ℚ)
      (sg : ∀ l c, (∃ i, c i ∈ outside B u r) → g l c = 0)
      (eg : ∀ x, w (t,b,y,x) = interp (V t) g x)
      (l : Fin n) (c : Ctx l (Letter B u r)) (hc : ∀ i, (c i).1 ≠ 0) (j : Fin B) (hj : j = 0 ∨ j = 1) :
      V t (mark t 0 j) * g l c = scale t * W (pos l (b,y,t,c) 0 j) := by
    have E := readPrefix hv hp hw l (b,y,t,c) ⟨ht,hc⟩ j hj
    let x := fill l (mark t 0 j) c
    change w (t,b,y,x) = _ at E
    rw [eg,readAt _ _ _ sg x l (by unfold x; rw [fill_at]; rfl)] at E
    simpa only [x,fill_at,drop_fill] using E
  have pw : Ports W H := by
    rintro l ⟨b,y,t,c⟩ ⟨ht,hc⟩
    obtain ⟨g,sg,eg⟩ := sw t ht b y
    have B := A t ht b y g sg eg l c hc
    apply mul_left_cancel₀ (scale_ne t)
    rw [← B 1 (.inr rfl),mul_left_comm,← B 0 (.inl rfl),(hv _ ht).1,(hv _ ht).2.1,one_mul]
  have kw : Keeps v W := by simpa only [build_zero] using hw.right 0
  have wz := rig W kw pw wa
  funext ⟨t,b,y,x⟩
  by_cases ht : t = 0
  · subst t; exact congrFun wz _
  obtain ⟨g,sg,eg⟩ := sw t ht b y
  have gz (l c) : g l c = 0 := by
    by_cases hc : ∀ i, (c i).1 ≠ 0
    · simpa only [(hv _ ht).1,one_mul,wz,Pi.zero_apply,mul_zero] using A t ht b y g sg eg l c hc 0 (.inl rfl)
    push Not at hc
    exact sg l c hc
  rw [eg]
  simp [interp,gz]

#print axioms complete
end GammaQ
