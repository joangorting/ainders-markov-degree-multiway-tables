import QRun
/- A local route is oriented from the output of x to the input of y.
   Equal consecutive data digits collapse without a sign change. -/
noncomputable section
namespace GammaQ
variable {B : ℕ} [NeZero B] {X : Type} [Box X B]
abbrev Pair (B : ℕ) := Fin B × Fin B
def Binary (x : Fin B) := x = 0 ∨ x = 1
def col (x : X) : Fin B := ⟨(color x).val,ZMod.val_lt _⟩
lemma col_inj {x y : X} (h : col x = col y) : color x = color y :=
  ZMod.val_injective B (congrArg Fin.val h)
def code (x y : X) := (col x,col y)
def written (c z : Pair B) := z = 0 ∨ z = (c.1,0) ∨ z = c
def writeF (B : ℕ) [NeZero B] : Pair B := (1,0)
def eraseF (B : ℕ) [NeZero B] : Pair B := (0,1)
def crossF (B : ℕ) [NeZero B] : Pair B := (1,1)

inductive Used (R : X → X → Prop) (x : X) : Pair B → Pair B → Fin B → Prop
| port (i) : Binary i → Used R x 0 0 i
| write {y z} : R x y → written (code x y) z → Used R x (writeF B) z 1
| erase {y z} : R y x → written (code y x) z → Used R x (eraseF B) z 0
| send {y} : R x y → Used R x (crossF B) (code x y) 1
| recv {y i} : R y x → Binary i → Used R x (crossF B) (code y x) i

variable {R : X → X → Prop} {x y : X} {p z : Pair B} {i : Fin B}
lemma Used.flags (h : Used R x p z i) : Binary p.1 ∧ Binary p.2 ∧ Binary i := by
  cases h <;> simp_all [Binary,writeF,eraseF,crossF]

lemma Used.cross (hb : 2 ≤ B) (h : Used R x (crossF B) z i) :
    col x = z.1 ∨ col x = z.2 := by
  generalize e : crossF B = p at h
  cases h <;> simp_all [crossF,writeF,eraseF,code,(digits_ne hb).symm]

variable {s : Set X} {a b : X} {m : ℕ} {H : ℚ} {f : X → ℚ}
lemma Run.data (hb : 2 ≤ B) (h : Run s a b m H R f) (r : R x y)
    (u : Used R x (writeF B) z 1 ∨ Used R y (eraseF B) z 0) : written (code x y) z := by
  have n0 : writeF B ≠ 0 := fun h => (digits_ne hb).symm (congrArg Prod.fst h)
  have n1 : eraseF B ≠ 0 := fun h => (digits_ne hb).symm (congrArg Prod.snd h)
  have nc : writeF B ≠ crossF B := fun h => digits_ne hb (congrArg Prod.snd h)
  have nd : eraseF B ≠ crossF B := fun h => digits_ne hb (congrArg Prod.fst h)
  have ne : writeF B ≠ eraseF B := fun h => (digits_ne hb).symm (congrArg Prod.fst h)
  rcases u with h'|h'
  · generalize e : writeF B = p, e' : (1 : Fin B) = i at h'
    cases h' with
    | write w d => rwa [← h.out r w] at d
    | _ => first | exact (n0 e).elim | exact (n1 e).elim | exact (nc e).elim | exact (nd e).elim | exact (ne e).elim
  generalize e : eraseF B = p, e' : (0 : Fin B) = i at h'
  cases h' with
  | erase w d => rwa [← h.inc r w] at d
  | _ => first | exact (n0 e).elim | exact (n1 e).elim | exact (nc e).elim | exact (nd e).elim | exact (ne e).elim | exact (ne e.symm).elim

def signD (x : Fin B) : ℚ := if x = 0 then 1 else -1
def signP (z : Pair B) := signD z.1 * signD z.2
@[simp] lemma signP_zero : signP (0 : Pair B) = 1 := by simp [signP,signD]

def valAt (H K : ℚ) (f : X → ℚ) (x : X) (p z : Pair B) (i : Fin B) : ℚ :=
  let v := K * f x
  if p = 0 then if i = 0 then v else H * v
  else if p = crossF B then
    if i = 0 then signP z * v
    else if col x = z.1 then signP z * (H * v) else -(signP z * v)
  else -(signP z * (if i = 0 then v else H * v))

variable {u r d n : ℕ} {l : Fin n}
abbrev SiteRel (B u r d : ℕ) {n : ℕ} (l : Fin n) :=
  Site B u r d l → Site B u r d l → Prop
def loc (x : Site B u r d l) (p z : Pair B) (i : Fin B) := pos l x (p,z,0) i

lemma locAxis (x : Site B u r d l) {g : Fin B → Help B × Fin B}
    (h : Axis g) : Axis (fun t => pos l x (g t).1 (g t).2) := by
  exact (((((h.right x.2.2.1).right (0 : Q B u)).fillSlot x.2.2.2).right x.2.1).right x.1)

lemma crossAxis {g : Fin B → Site B u r d l} (h : Axis g) (p z : Pair B) (i : Fin B) :
    Axis (fun t => loc (g t) p z i) := by
  obtain ⟨j,hj,c⟩ := h
  let F (t) := (mark (u := u) (g t).2.2.1 (p,z,0) i,(g t).2.2.2)
  have aux (q : Ix (Q B r × Bulk.Ctx l (Letter B u r)))
      (hq : ∀ t, enc ((g t).2.2) q = t)
      (cq : ∀ j, j ≠ q → ∀ t v, enc ((g t).2.2) j = enc ((g v).2.2) j) : Axis F := by
    rcases q with q|q
    · refine ⟨.inl (.inr (.inl q)),hq,?_⟩
      rintro ((j|j|j)|j) e
      · exact fun _ _ => rfl
      · exact cq (.inl j) (fun h => e (by rw [Sum.inl.inj h]))
      · exact fun _ _ => rfl
      exact cq (.inr j) (by simp)
    refine ⟨.inr q,hq,?_⟩
    rintro ((j|j|j)|j) e
    · exact fun _ _ => rfl
    · exact cq (.inl j) (by simp)
    · exact fun _ _ => rfl
    exact cq (.inr j) (fun h => e (by rw [Sum.inr.inj h]))
  let W (t) := (Equiv.funSplitAt l (Letter B u r)).symm (F t)
  have fixed (t v) (e : ∀ j, enc ((g t).2.2) j = enc ((g v).2.2) j) : W t = W v := by
    have H := enc.injective (funext e)
    simp only [W,F,H]
  rcases j with j|j|j
  · have eq (t) : loc (g t) p z i = ((g t).1,(g 0).2.1,W 0) := by
      have A : (g t).2.1 = (g 0).2.1 := enc.injective (funext fun k => c (.inr (.inl k)) (by simp) _ _)
      exact Prod.ext rfl (Prod.ext A (fixed t 0 fun k => c (.inr (.inr k)) (by simp) _ _))
    simp_rw [eq]
    exact (show Axis (fun t => (g t).1) from ⟨j,hj,fun k e =>
      c (.inl k) (fun h => e (Sum.inl.inj h))⟩).left _
  · have eq (t) : loc (g t) p z i = ((g 0).1,(g t).2.1,W 0) := by
      exact Prod.ext (c (.inl ()) (by simp) t 0) (Prod.ext rfl
        (fixed t 0 fun k => c (.inr (.inr k)) (fun e => by cases Sum.inr.inj e) _ _))
    simp_rw [eq]
    exact ((show Axis (fun t => (g t).2.1) from ⟨j,hj,fun k e =>
      c (.inr (.inl k)) (fun h => e (Sum.inl.inj (Sum.inr.inj h)))⟩).left _).right _
  have eq (t) : loc (g t) p z i = ((g 0).1,(g 0).2.1,W t) := by
    exact Prod.ext (c (.inl ()) (by simp) t 0) (Prod.ext
      (enc.injective (funext fun k => c (.inr (.inl k)) (fun e => by cases Sum.inr.inj e) _ _)) rfl)
  simp_rw [eq]
  exact ((splitAxis l (aux j hj fun k e =>
    c (.inr (.inr k)) (fun h => e (Sum.inr.inj (Sum.inr.inj h))))).right _).right _

structure Agrees (v : Layer B u r d n → ℚ) (l : Fin n) (R : SiteRel B u r d l)
    (A : Site B u r d l → Pair B → Pair B → Fin B → ℚ) : Prop where
  atCell : ∀ x, Good x → ∀ p z i, Used R x p z i → v (loc x p z i) = A x p z i
  only : ∀ x p z i, Good x ∨ p ≠ 0 → v (loc x p z i) ≠ 0 → Good x ∧ Used R x p z i
end GammaQ
