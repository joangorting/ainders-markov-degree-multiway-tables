import GammaPack
/-! Serialize all diagonal ratios. The induction builds a labelled Gray
path without needing a closed formula for the ordering. -/
noncomputable section
namespace Gamma
open Fiber75 Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
def Near (a b : Cube ι) := a ≠ b ∧ ∃ i, ∀ j, j ≠ i → a j = b j

lemma edge_row {a b : Cube ι} (h : Near a b) :
    ∃ r : ι → T, ∀ v, ev r v = -(v a + v b) := by
  obtain ⟨ne,i,hi⟩ := h
  have ab : a i ≠ b i := fun e => ne (funext fun j => by
    by_cases q : j = i
    · exact q ▸ e
    · exact hi j q)
  let r : ι → T := fun j => if j = i then 2 else pt a j
  have f (x y : Bit) : (binFactor x.castSucc y : ℚ) = if x = y then 1 else 0 := by
    fin_cases x <;> fin_cases y <;> decide
  have c (z : Cube ι) : coeff r z =
      (if z = a then (-1:ℚ) else 0) + (if z = b then -1 else 0) := by
    unfold coeff
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have E : (∏ j ∈ univ.erase i, (binFactor (r j) (z j) : ℚ)) =
        if z = a ∨ z = b then 1 else 0 := by
      rw [prod_congr (s₂ := univ.erase i) (g := fun j => if a j = z j then (1:ℚ) else 0)
        rfl (fun j hj => by simp [r,ne_of_mem_erase hj,pt,f]),prod_boole]
      congr 1
      apply propext
      simp only [mem_erase,mem_univ,and_true]
      constructor
      · intro H
        have cases2 : ∀ x y t : Bit, x ≠ y → t = x ∨ t = y := by decide
        rcases cases2 _ _ (z i) ab with e|e
        · exact Or.inl (funext fun j => if hj : j = i then by rw [hj,e] else (H j hj).symm)
        · exact Or.inr (funext fun j => if hj : j = i then by rw [hj,e] else (H j hj).symm.trans (hi j hj))
      · rintro (rfl|rfl)
        · exact fun _ _ => rfl
        · exact hi
    rw [E]
    by_cases u : z = a
    · simp [r,binFactor,u,ne]
    by_cases w : z = b <;> simp [r,binFactor,u,w,ne.symm]
  refine ⟨r,fun v => ?_⟩
  rw [ev_eq]
  simp [c,add_mul,ite_mul,sum_add_distrib,add_comm]

def Walk (s : Finset (Cube ι)) (m : Cube ι → ℕ) (a : Cube ι) (d : Bool) :=
  ∃ (b : Cube ι) (f : V ι) (c : Cube ι → Bool), b ∈ s ∧ c a = d ∧ f a = 1 ∧
    (m b : ℚ) * f b = (∏ x ∈ s, m x : ℕ) ∧
    ∀ g : V ι, (∀ x ∈ s, ∀ y ∈ s, Near x y → c x ≠ c y →
      (m x : ℚ) * f x = f y → (m x : ℚ) * g x = g y) →
      (m b : ℚ) * g b = (∏ x ∈ s, m x : ℕ) * g a

omit [DecidableEq ι] in
lemma joinWalk {s t : Finset (Cube ι)} (dis : Disjoint s t)
    {m : Cube ι → ℕ} {a : Cube ι} {d : Bool} (ha : a ∈ s) (left : Walk s m a d)
    (right : ∀ b ∈ s, ∀ e, ∃ u ∈ t, Near b u ∧ Walk t m u e) : Walk (s ∪ t) m a d := by
  classical
  obtain ⟨b,f,c,hb,ca,fa,fb,hL⟩ := left
  obtain ⟨u,hu,near,z,p,q,hz,qu,pu,pz,hR⟩ := right b hb (!c b)
  let k : ℚ := ↑(∏ x ∈ s, m x : ℕ)
  let F : V ι := fun x => if x ∈ s then f x else k * p x
  let C := fun x => if x ∈ s then c x else q x
  have fs (x) (hx : x ∈ s) : F x = f x := by simp [F,hx]
  have cs (x) (hx : x ∈ s) : C x = c x := by simp [C,hx]
  have ft (x) (hx : x ∈ t) : F x = k * p x := by simp [F,disjoint_right.mp dis hx]
  have ct (x) (hx : x ∈ t) : C x = q x := by simp [C,disjoint_right.mp dis hx]
  refine ⟨z,F,C,mem_union_right _ hz,(cs _ ha).trans ca,(fs _ ha).trans fa,?_,?_⟩
  · rw [ft _ hz,mul_left_comm,pz,prod_union dis,Nat.cast_mul]
  intro g h
  have L := hL g fun x hx y hy n e l =>
    h x (mem_union_left _ hx) y (mem_union_left _ hy) n
      (by rwa [cs _ hx,cs _ hy]) (by rwa [fs _ hx,fs _ hy])
  have R := hR g fun x hx y hy n e l =>
    h x (mem_union_right _ hx) y (mem_union_right _ hy) n
      (by rwa [ct _ hx,ct _ hy]) (by rw [ft _ hx,ft _ hy,mul_left_comm,l])
  have E := h b (mem_union_left _ hb) u (mem_union_right _ hu) near
    (by rw [cs _ hb,ct _ hu,qu]; cases c b <;> decide)
    (by rw [fs _ hb,ft _ hu,pu,mul_one,fb])
  rw [R,← E,L,prod_union dis,Nat.cast_mul]
  ring

lemma walk_cube (m : Cube ι → ℕ) (a : Cube ι) :
    Walk univ m a true := by
  suffices H : ∀ (I : Finset ι) (s : Finset (Cube ι)),
      (∀ x ∈ s, ∀ y ∈ s, ∀ j ∉ I, x j = y j) →
      (∀ x ∈ s, ∀ j ∈ I, ∀ t, Function.update x j t ∈ s) →
      ∀ b ∈ s, ∀ d, Walk s m b d by
    exact H univ univ (by simp) (by simp) a (mem_univ _) _
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro s h _ b hb d
    have e : s = {b} := by
      ext x
      simp only [mem_singleton]
      exact ⟨fun hx => funext fun j => h x hx b hb j (notMem_empty _),fun q => q.symm ▸ hb⟩
    rw [e]
    exact ⟨b,fun _ => 1,fun _ => d,by simp,rfl,rfl,by simp,fun _ _ => by simp⟩
  | @insert i I hi ih =>
    intro s h upd b hb d
    let P := fun x : Cube ι => x i = b i
    let S := s.filter P
    let T' := s.filter fun x => ¬ P x
    have side (p : Bit → Prop) [DecidablePred p] (e : ∀ x y, p x → p y → x = y)
        (a' : Cube ι) (ha' : a' ∈ s.filter fun x => p (x i)) (d') :
        Walk (s.filter fun x => p (x i)) m a' d' := by
      refine ih _ ?_ ?_ a' ha' d'
      · intro x hx y hy j hj
        have X := mem_filter.mp hx
        have Y := mem_filter.mp hy
        by_cases ji : j = i
        · rw [ji]; exact e _ _ X.2 Y.2
        exact h x X.1 y Y.1 j (by simp [ji,hj])
      · intro x hx j hj t
        have X := mem_filter.mp hx
        exact mem_filter.mpr ⟨upd x X.1 j (mem_insert_of_mem hj) t,by
          rw [Function.update_of_ne (show i ≠ j from fun u => hi (u.symm ▸ hj))]
          exact X.2⟩
    have eq : S ∪ T' = s := filter_union_filter_not_eq _ _
    rw [← eq]
    have bs : b ∈ S := mem_filter.mpr ⟨hb,rfl⟩
    apply joinWalk (disjoint_filter_filter_not _ _ _) bs
      (side (fun x => x = b i) (fun _ _ x y => x.trans y.symm) _ bs d)
    intro x hx color
    obtain ⟨xs,xi⟩ := mem_filter.mp hx
    let t : Bit := if b i = 0 then 1 else 0
    have tn : t ≠ b i := by unfold t; generalize b i = v; fin_cases v <;> decide
    let y := Function.update x i t
    have yt : y ∈ T' := mem_filter.mpr ⟨upd x xs i (mem_insert_self _ _) t,by simpa [P,y] using tn⟩
    refine ⟨y,yt,⟨?_,i,fun j hj => (Function.update_of_ne hj _ _).symm⟩,
      side (fun u => u ≠ b i) ?_ _ yt color⟩
    · intro he
      apply tn
      calc
        t = y i := by simp [y]
        _ = x i := congrFun he.symm i
        _ = b i := xi
    · have l : ∀ u v w : Bit, u ≠ w → v ≠ w → u = v := by decide
      exact fun _ _ => l _ _ _
end Gamma
