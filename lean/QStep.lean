import QRouting
/- Expose the clean face and close the dense induction. -/
noncomputable section
namespace GammaQ
open Finset ReviewQ
open scoped Classical
abbrev Helpers := (Unit ⊕ Unit) ⊕ (Unit ⊕ Unit) ⊕ Unit
abbrev Axes (u r d n : ℕ) :=
  Fin r × Unit ⊕ Unit ⊕ Fin d × Unit ⊕
    Fin n × (Fin u × Unit ⊕ Fin r × Unit ⊕ Helpers ⊕ Unit)
abbrev Free (r n : ℕ) := Fin n × (Fin r × Unit ⊕ Helpers)
variable {u r d n : ℕ}
def freeAx (j : Free r n) : Axes u r d n :=
  .inr (.inr (.inr (j.1, .inr (Sum.map id Sum.inl j.2))))
def endpoint (i : Fin n) : Axes u r d n :=
  .inr (.inr (.inr (i,.inr (.inr (.inr ())))))
def exposed (hn : 0 < n) : Finset (Axes u r d n) :=
  insert (endpoint ⟨0,hn⟩ : Axes u r d n) ((univ : Finset (Free r n)).image freeAx)

lemma free_inj : Function.Injective (freeAx (u := u) (r := r) (d := d) (n := n)) := by
  rintro ⟨x,i|i⟩ ⟨y,j|j⟩ h <;> simp [freeAx] at h <;> simp [h]

lemma exposed_card (hn : 0 < n) :
    (exposed (u := u) (r := r) (d := d) hn).card = 1+n*(r+5) := by
  have ne (i : Fin n) (x : Free r n) : freeAx x ≠ (endpoint i : Axes u r d n) := by
    rcases x with ⟨_,i|i⟩ <;> simp [endpoint,freeAx]
  unfold exposed
  rw [card_insert_of_notMem (by simp [ne]),card_image_of_injective _ free_inj]
  simp [Free,Helpers,add_comm]


variable {B : ℕ} [NeZero B]
def tip (U : Q B u) (T : Q B r) (j : ℕ) : Prefix B u r d n := (0,plain U T 0 j)

lemma adjacent (U : Q B u) (T : Q B r) (hn : 0 < n) (i : Axes u r d n)
    (hi : i ≠ endpoint ⟨0,hn⟩) :
    enc (tip U T 0 : Prefix B u r d n) i = enc (tip U T 1 : Prefix B u r d n) i := by
  rcases i with _|_|_|⟨j,_|_|_|⟨⟩⟩ <;> try rfl
  have h : j.val ≠ 0 := fun e => hi (congrArg endpoint (Fin.ext e))
  change (if j.val < 0 then (1:Fin B) else 0) = (if j.val < 1 then 1 else 0)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

lemma clean (hb : 2 ≤ B) {U : Q B u} {T : Q B r} (hu : U ≠ 0) (hn : 0 < n)
    {R : Graph B u r d n} (z : Layer B u r d n) (hz : Occupied U T R z)
    (e : ∀ i : Axes u r d n, i ∉ exposed hn →
      enc ((0 : Q B r),z) i = enc (tip U T 0 : Prefix B u r d n) i) :
    z = plain U T 0 0 ∨ z = plain U T 0 1 := by
  have sw0 : z.1 = 0 := e (.inr (.inl ())) (by simp [exposed,endpoint,freeAx])
  have out (i : Fin n) : (z.2.2 i).1 = U := by
    funext j
    exact e (.inr (.inr (.inr (i,.inl (j,()))))) (by simp [exposed,endpoint,freeAx])
  have ep (i : Fin n) (hi : i.val ≠ 0) : (z.2.2 i).2.2.2 = 0 := by
    apply e (endpoint i)
    simp only [exposed,mem_insert,mem_image]
    rintro (eq|⟨⟨j,k|k⟩,_,eq⟩)
    · simp [endpoint] at eq
      exact hi (by rw [eq])
    · simp [endpoint,freeAx] at eq
    simp [endpoint,freeAx] at eq
  have bound (b j) (hj : j ≤ n) (eq : z = plain U T b j) :
      z = plain U T 0 0 ∨ z = plain U T 0 1 := by
    subst z
    change b = 0 at sw0
    subst b
    have le : j ≤ 1 := by
      by_contra! h
      have q := ep ⟨1,by omega⟩ (by simp)
      simp [plain,pattern,ordinary,h,(digits_ne hb).symm] at q
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp

  have P := hz.noP (fun i e => hu ((out i).symm.trans e))
  rcases P with ⟨j,hj,e'⟩|e'
  · exact bound _ _ hj e'
  exact bound _ _ le_rfl e'

theorem denseStep (hb : 2 ≤ B) (u r d n : ℕ) (H : ℚ) (hu : 0 < u) (hr : 0 < r) (hn : 0 < n)
    (seed : Seed B (u+(r+6)) (r+6) H) :
    Seed B (r+(d+1)+n*(u+(r+6))) (1+n*(r+5)) (-(H^(n*mult B u r d n))) := by
  obtain ⟨U,_,edge,pathU⟩ := nonzero hb u hu
  obtain ⟨T,_,_,pathT⟩ := nonzero hb r hr
  obtain ⟨V,hV⟩ := tags hb seed
  obtain ⟨R,v,hp,c,va,vb,cover⟩ := chain hb edge pathU pathT hn H d
  have dim : Fintype.card (Axes u r d n) = r+(d+1)+n*(u+(r+6)) := by
    simp [Axes,Helpers]; ring
  have mark : (endpoint ⟨0,hn⟩ : Axes u r d n) ∈ exposed hn := mem_insert_self ..
  refine ⟨Prefix B u r d n,inferInstance,inferInstance,build V v,tip U T 0,tip U T 1,exposed hn,
    endpoint ⟨0,hn⟩,dim,(exposed_card hn).ge,mark,?_,adjacent U T hn,?_,?_,complete hV hp (c.circuit cover H),?_⟩
  · intro h
    have e := congrArg (fun z : Prefix B u r d n => ends z.2 ⟨0,hn⟩) h
    simp [tip,ends,plain,pattern,ordinary,digits_ne hb] at e
  · exact (build_zero ..).trans va
  · exact (build_zero ..).trans vb
  rintro ⟨t,z⟩ eq na nb
  have t0 : t = 0 := by
    funext j
    apply eq (.inl (j,()))
    change (Sum.inl (j,()) : Axes u r d n) ∉ exposed hn
    simp [exposed,endpoint,freeAx]
  subst t
  rw [build_zero]
  by_contra nz
  rcases clean hb pathU.ends.1 hn z (cover _ nz) eq with rfl|rfl
  · exact na rfl
  exact nb rfl

theorem step (hb : 2 ≤ B) (j r d n : ℕ) (H : ℚ) (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (hj : r+6 < j) (seed : Seed B j (r+6) H) :
    Seed B (r+d+n*j) (1+n*(r+5)) (-(H^ReviewQ.count B j r n d)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let u := j-(r+6)
  have e : j = u+(r+6) := by unfold u; omega
  rw [e] at seed ⊢
  have q : B^(u+(r+6))-B^(r+6) = (B^u-1)*B^(r+6) := by
    rw [pow_add,Nat.sub_mul,one_mul]
  have C : ReviewQ.count B (u+(r+6)) r n (d+1) = n*mult B u r d n := by
    unfold ReviewQ.count mult
    rw [q]; ring
  rw [C]
  exact denseStep hb _ _ _ _ _ (by unfold u; omega) hr hn seed

omit [NeZero B] in
lemma Seed.weaken {k s t : ℕ} {G : ℚ} (h : Seed B k s G) (ht : t ≤ s) : Seed B k t G := by
  obtain ⟨X,bx,fx,v,a,b,F,i,hk,hs,h⟩ := h
  exact ⟨X,bx,fx,v,a,b,F,i,hk,ht.trans hs,h⟩

def Witness (B j s e : ℕ) := ∃ G : ℚ, Seed B j s G ∧ |G| = ((8^e : ℕ) : ℚ)

theorem base (hb : 2 ≤ B) : Witness B 10 7 1 :=
  ⟨-8,Eight.padded hb,by norm_num⟩

theorem dense (hb : 2 ≤ B) (j s e r n d k t : ℕ) (seed : Witness B j s e)
    (hr : 0 < r) (hn : 0 < n) (hd : 0 < d) (hj : r+6 < j) (hs : r+6 ≤ s)
    (hk : k = r+d+n*j) (ht : t ≤ 1+n*(r+5)) :
    Witness B k t (e * ReviewQ.count B j r n d) := by
  obtain ⟨G,hG,eq⟩ := seed
  subst k
  refine ⟨_,(step hb j r d n G hr hd hn hj (hG.weaken hs)).weaken ht,?_⟩
  rw [abs_neg,abs_pow,eq,pow_mul]; norm_cast

theorem witnesses (hb : 3 ≤ B) (k) (hk : 32 ≤ k) :
    Witness B k (face k) (exponent B k) :=
  propagate B hb (Witness B) (base (by omega)) (dense (by omega)) k hk

#print axioms dense
#print axioms witnesses
end GammaQ
