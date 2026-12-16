import QWire
noncomputable section
namespace GammaQ
variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r}

def first (U : Q B u) (T : Q B r) (l : Fin n) : Layer B u r d n :=
  loc (corner U T l l.val) 0 0 0
def last (U : Q B u) (T : Q B r) (l : Fin n) : Layer B u r d n :=
  loc (corner U T l (l.val+1)) 0 0 1
def level (B u r d n : ℕ) (H : ℚ) (j : ℕ) : ℚ := -(H ^ (j * mult B u r d n))
abbrev Data (B u r d : ℕ) {n : ℕ} (l : Fin n) :=
  Site B u r d l → Pair B → Pair B → Fin B → ℚ

def GainStep (x y : Layer B u r d n) :=
  ∃ (l : Fin n) (s : Site B u r d l), Good s ∧ x = pos l s 0 0 ∧ y = pos l s 0 1

def Accept (w : Layer B u r d n → ℚ) :=
  ∀ l (s : Site B u r d l), Good s → w (pos l s 0 0) = 0 → w (pos l s 0 1) = 0

lemma Ports.accept {H : ℚ} {w : Layer B u r d n → ℚ} (p : Ports w H) : Accept w :=
  fun l s h e => (p l s h).trans (by rw [e,mul_zero])

lemma slot (hb : 2 ≤ B) {U' T'} (hu : Trail {x | x ≠ 0} U U' (B^u-1))
    (ht : Trail {x | x ≠ 0} T T' (B^r-1)) (l : Fin n) (H : ℚ) (d : ℕ) :
    ∃ (R : SiteRel B u r d l) (A : Data B u r d l), ∀ v, Agrees v l R A →
      (∀ x, Good x → v (pos l x 0 1) = H * v (pos l x 0 0)) ∧
      v (first U T l) = level B u r d n H l.val ∧
      v (last U T l) = level B u r d n H (l.val+1) ∧
      ∀ w, Follows v w → Accept w → w (first U T l) = 0 →
        ∀ x, Good x → ∀ p z i, Used R x p z i → w (loc x p z i) = 0 := by
  let path := slotPath (d := d) hb U T hu ht l
  obtain ⟨R,f,run⟩ := path.run H
  let K := level B u r d n H l.val
  refine ⟨R,valAt H K f,fun v hv => ?_⟩
  have P (x) (hx : Good x) : v (pos l x 0 0) = K * f x := by
    exact (hv.atCell _ hx _ _ _ (.port 0 (.inl rfl))).trans (by simp [valAt])
  have Q (x) (hx : Good x) : v (pos l x 0 1) = H * (K * f x) := by
    exact (hv.atCell _ hx _ _ _ (.port 1 (.inr rfl))).trans (by simp [valAt,(digits_ne hb).symm])
  refine ⟨fun x hx => by rw [P _ hx,Q _ hx],?_,?_,?_⟩
  · exact (P _ path.ends.1).trans (by rw [run.start,mul_one])
  · apply (Q _ path.ends.2.1).trans
    rw [mul_left_comm,run.finish]
    unfold K level
    rw [add_mul,one_mul,pow_add,neg_mul]
  intro w hw pw wa
  have out (x) (hx : Good x) (h : w (loc x 0 0 0) = 0) : w (loc x 0 0 1) = 0 :=
    pw l x hx h
  have Z := run.reach (fun x => w (loc x 0 0 0) = 0) wa
    (fun x _ e h => (wire hb run hv hw e (out x (run.link e).1 h)).1)
  have W {x y} (e : R x y) := wire hb run hv hw e (out x (run.link e).1 (Z _ (run.link e).1))
  intro x hx p z i hi
  cases hi with
  | port j hj =>
    rcases hj with rfl|rfl
    · exact Z x hx
    exact out x hx (Z x hx)
  | write e h => exact (W e).2.1 _ h
  | erase e h => exact (W e).2.2.1 _ h
  | send e => exact (W e).2.2.2.1
  | recv e h => exact (W e).2.2.2.2 _ h

#print axioms slot
end GammaQ
