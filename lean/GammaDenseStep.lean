import GammaDenseChain
import GammaRecurrence

/-! Re-expose a clean face and close the dense step with the exact count. -/
noncomputable section
namespace Gamma.Dense
open Finset
open scoped Classical
abbrev Axes (u r d n : ℕ) :=
  Fin r × Unit ⊕ Unit ⊕ Fin d × Unit ⊕
    Fin n × (Fin u × Unit ⊕ Fin r × Unit ⊕ (Unit ⊕ Unit) ⊕ Unit)
abbrev Free (r n : ℕ) := Fin n × (Fin r × Unit ⊕ Unit ⊕ Unit)
variable {u r d n H : ℕ}
def freeAx (j : Free r n) : Axes u r d n :=
  .inr (.inr (.inr (j.1, .inr (Sum.map id Sum.inl j.2))))
def endpoint (i : Fin n) : Axes u r d n :=
  .inr (.inr (.inr (i,.inr (.inr (.inr ())))))
def exposed (hn : 0 < n) : Finset (Axes u r d n) :=
  insert (endpoint ⟨0,hn⟩ : Axes u r d n) ((univ : Finset (Free r n)).image freeAx)

lemma free_inj : Function.Injective (freeAx (u := u) (r := r) (d := d) (n := n)) := by
  rintro ⟨x,i|i⟩ ⟨y,j|j⟩ h <;> simp [freeAx] at h <;> simp [h]

lemma exposed_card (hn : 0 < n) :
    (exposed (u := u) (r := r) (d := d) hn).card = 1+n*(r+2) := by
  have ne (i : Fin n) (x : Free r n) : freeAx x ≠ (endpoint i : Axes u r d n) := by
    rcases x with ⟨_,i|i⟩ <;> simp [endpoint,freeAx]
  unfold exposed
  rw [card_insert_of_notMem (by simp [ne]),card_image_of_injective _ free_inj]
  simp [Free,add_comm]

def tip (U : Q u) (T : Q r) (j : ℕ) : Prefix u r d n := (0,plain U T 0 j)

lemma adjacent (U : Q u) (T : Q r) (hn : 0 < n) (i : Axes u r d n)
    (hi : i ≠ endpoint ⟨0,hn⟩) :
    enc (tip U T 0 : Prefix u r d n) i = enc (tip U T 1 : Prefix u r d n) i := by
  rcases i with _|_|_|⟨j,_|_|_|⟨⟩⟩ <;> try rfl
  have h : j.val ≠ 0 := fun e => hi (congrArg endpoint (Fin.ext e))
  change (if j.val < 0 then (1:Bit) else 0) = (if j.val < 1 then 1 else 0)
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

lemma clean {U : Q u} {T : Q r} (hu : U ≠ 0) (hn : 0 < n)
    (z : Layer u r d n) (hz : touched U T z)
    (e : ∀ i : Axes u r d n, i ∉ exposed hn →
      enc ((0 : Q r),z) i = enc (tip U T 0 : Prefix u r d n) i) :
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
      simp [plain,pattern,ordinary,h] at q
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp
  rcases hz with ⟨l,x,h,b,_,_,rfl⟩|⟨l,k,_,rfl⟩|⟨j,hj,e'⟩|e'
  · exact (hu ((out l).symm.trans (pos_face ..))).elim
  · exact (hu ((out l).symm.trans (bridge_faces U T l k d).1)).elim
  · exact bound _ _ hj e'
  exact bound _ _ le_rfl e'

theorem denseStep (u r d n H : ℕ) (hu : 0 < u) (hr : 0 < r) (hn : 0 < n)
    (seed : Seed (u+(r+3)) (r+3) H) :
    Seed (r+(d+1)+n*(u+(r+3))) (1+n*(r+2)) (H^(n*mult u r d n)) := by
  obtain ⟨U,_,edge,pathU⟩ := nonzero u hu
  obtain ⟨T,_,_,pathT⟩ := nonzero r hr
  obtain ⟨V,hV⟩ := tags seed
  obtain ⟨v,hp,c,va,vb,cover⟩ := chain edge pathU pathT hn H d
  have dim : Fintype.card (Axes u r d n) = r+(d+1)+n*(u+(r+3)) := by
    simp [Axes]; ring
  have mark : (endpoint ⟨0,hn⟩ : Axes u r d n) ∈ exposed hn := mem_insert_self ..
  refine ⟨Prefix u r d n,inferInstance,inferInstance,build V v,tip U T 0,tip U T 1,exposed hn,
    endpoint ⟨0,hn⟩,dim,(exposed_card hn).ge,mark,?_,adjacent U T hn,?_,?_,complete hV hp c,?_⟩
  · exact fun h => plain_ne hn _ _ (by decide : 0 < 1)
      (congrArg (fun x : Prefix u r d n => x.2) h)
  · exact (build_zero ..).trans va
  · rw [tip,build_zero,vb,level,Nat.cast_pow]
  rintro ⟨t,z⟩ eq na nb
  have t0 : t = 0 := by
    funext j
    apply eq (.inl (j,()))
    change (Sum.inl (j,()) : Axes u r d n) ∉ exposed hn
    simp [exposed,endpoint,freeAx]
  subst t
  rw [build_zero]
  by_contra nz
  rcases clean pathU.ends.1 hn z (cover _ nz) eq with rfl|rfl
  · exact na rfl
  exact nb rfl

theorem step (j r d n H : ℕ) (hr : 0 < r) (hd : 0 < d) (hn : 0 < n) (hj : r+3 < j)
    (seed : Seed j (r+3) H) :
    Seed (r+d+n*j) (1+n*(r+2)) (H^count j r n d) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let u := j-(r+3)
  have e : j = u+(r+3) := by unfold u; omega
  rw [e] at seed ⊢
  have q : 2^(u+(r+3))-2^(r+3) = (2^u-1)*2^(r+3) := by
    rw [pow_add,Nat.sub_mul,one_mul]
  have C : count (u+(r+3)) r n (d+1) = n*mult u r d n := by
    unfold count mult
    rw [q]; ring
  rw [C]
  exact denseStep _ _ _ _ _ (by unfold u; omega) hr hn seed
end Gamma.Dense
