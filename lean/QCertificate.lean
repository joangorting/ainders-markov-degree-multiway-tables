import QStep

/- Additional interfaces for checking the combinatorial construction separately. -/
noncomputable section
namespace GammaQ
open scoped Classical
variable {B u r d n : ℕ}

theorem Trail.toList {X : Type} [Box X B] {s : Set X} {a b : X} (h : Trail s a b n) :
    ∃ L : List X, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ s) ∧ L.length = n ∧
      L.head? = some a ∧ L.getLast? = some b ∧ L.IsChain (fun x y => Edge x y ∧ x ≠ y) := by
  induction h with
  | one a => exact ⟨[a],by simp⟩
  | @join s t a b c e n m L K dis step left right =>
    obtain ⟨xs,nx,mx,lx,hx,tx,cx⟩ := left
    obtain ⟨ys,ny,my,ly,hy,ty,cy⟩ := right
    refine ⟨xs ++ ys,List.nodup_append.mpr ⟨nx,ny,?_⟩,?_,by simp [lx,ly],
      by simp [List.head?_append,hx],by simp [List.getLast?_append,ty],cx.append cy ?_⟩
    · rintro x h y k rfl
      exact Set.disjoint_left.mp dis ((mx _).mp h) ((my _).mp k)
    · simp [mx,my]
    simp only [tx,hy,Option.mem_def,Option.some.injEq,forall_eq']
    exact ⟨step,fun h => Set.disjoint_left.mp dis L.ends.2.1 (h.symm ▸ K.ends.1)⟩

variable [NeZero B]
abbrev PairIndex (B u r d n : ℕ) [NeZero B] :=
  Σ l : Fin n, {x : Site B u r d l // Good x}

theorem pair_count (hb : 2 ≤ B) (hu : 0 < u) (hr : 0 < r) :
    Fintype.card (PairIndex B u r d n) = ReviewQ.count B (u+(r+6)) r n (d+1) := by
  obtain ⟨U,_,_,pu⟩ := nonzero hb _ hu
  obtain ⟨T,_,_,pt⟩ := nonzero hb _ hr
  have C (l : Fin n) : Fintype.card {x : Site B u r d l // Good x} = mult B u r d n := by
    obtain ⟨L,nd,mem,len,_⟩ := (slotPath (d := d) hb U T pu pt l).toList
    have e : L.toFinset = Finset.univ.filter Good := by ext x; simp [mem]
    rw [Fintype.card_subtype,← e,List.toFinset_card_of_nodup nd,len]
  rw [Fintype.card_sigma]
  simp only [C,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have sub : B^(u+(r+6))-B^(r+6) = (B^u-1)*B^(r+6) := by
    rw [pow_add,Nat.sub_mul,one_mul]
  unfold mult ReviewQ.count
  rw [sub]; ring

def address (p : PairIndex B u r d n × Fin B) : Layer B u r d n :=
  pos p.1.1 p.1.2.val 0 p.2

lemma address_injective : Function.Injective (address (B := B) (u := u) (r := r) (d := d) (n := n)) := by
  rintro ⟨⟨l,⟨x,hx⟩⟩,i⟩ ⟨⟨k,⟨y,hy⟩⟩,j⟩ h
  change pos l x 0 i = pos k y 0 j at h
  obtain rfl := sameSlot hy h
  obtain ⟨rfl,_,rfl⟩ := sameSite h
  rfl

theorem independent_pairs (hb : 2 ≤ B) {H : ℚ} {V : Q B r → Letter B u r → ℚ}
    (hv : Tags V H) (X : PairIndex B u r d n → ℚ) :
    ∃ v : Layer B u r d n → ℚ, Ports v H ∧
      ∀ p : PairIndex B u r d n, v (address (p,0)) = X p ∧ v (address (p,1)) = H * X p ∧
      ∀ i, Binary i → ∑ t, build V v (t,address (p,i)) = 0 := by
  let f (z : PairIndex B u r d n × Fin B) := if z.2 = 0 then X z.1 else H * X z.1
  let v := Function.extend address f (fun _ => 0)
  have E (p : PairIndex B u r d n) (i) : v (address (p,i)) = f (p,i) :=
    address_injective.extend_apply _ _ _
  have P (p) : v (address (p,0)) = X p ∧ v (address (p,1)) = H * X p :=
    ⟨(E p _).trans (by simp [f]),(E p _).trans (by simp [f,(digits_ne hb).symm])⟩
  have port : Ports v H := by
    intro l x hx
    let p : PairIndex B u r d n := ⟨l,x,hx⟩
    exact (P p).2.trans (congrArg (H * ·) (P p).1.symm)
  refine ⟨v,port,fun p => ⟨(P p).1,(P p).2,?_⟩⟩
  intro i hi
  obtain ⟨l,x,hx⟩ := p
  let t := x.2.2.1
  have ht : t ≠ 0 := hx.1
  change ∑ a, build V v (a,pos l x 0 i) = 0
  rw [← Finset.sum_subset (Finset.subset_univ ({0,t} : Finset (Q B r))) (by
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [build_port hv port j hj.1 _ _ hx i hi,ite_eq_right hj.2]),Finset.sum_pair ht.symm,
    build_zero,build_port hv port t ht _ _ hx i hi,ite_eq_left (show t = x.2.2.1 from rfl)]
  simp [scale]

/-- Every solution preserving the occupied layer's zero boxes and gain relations
    is the same scalar multiple, fixed by its value at the start. -/
theorem Circuit.unique {v : Layer B u r d n → ℚ} {a} {H} (h : Circuit v a H)
    (start : v a = 1) (pv : Ports v H) {w} (k : Keeps v w) (pw : Ports w H) :
    ∀ x, w x = w a * v x := by
  let z x := w x - w a * v x
  have kz : Keeps v z := by
    intro f hf e
    simp only [z,mul_sub,Finset.sum_sub_distrib,k _ hf e,mul_left_comm (f _) (w a),
      ← Finset.mul_sum,e,mul_zero,sub_zero]
  have pz : Ports z H := by
    intro l x hx
    unfold z
    rw [pv _ _ hx,pw _ _ hx]; ring
  exact fun x => sub_eq_zero.mp (congrFun (h z kz pz (by simp [z,start])) x)

#print axioms Trail.toList
#print axioms pair_count
#print axioms independent_pairs
#print axioms Circuit.unique
end GammaQ
