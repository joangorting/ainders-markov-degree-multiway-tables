import QLocal
/- The ten intra-block lines. A zero color skips one write and one erase. -/
noncomputable section
namespace GammaQ
variable {B u r d n : ℕ} [NeZero B] {l : Fin n} {H K : ℚ}
  {R : SiteRel B u r d l} {f : Site B u r d l → ℚ} {v w : Layer B u r d n → ℚ}
  {a b x y : Site B u r d l} {m : ℕ}

lemma axA (x : Site B u r d l) (b : Fin B) (z : Pair B) (i : Fin B) :
    Axis (fun t => loc x (t,b) z i) :=
  locAxis x (g := fun t => (((t,b),z,0),i)) (((digitAxis.left b).left (z,0)).left i)
lemma axB (x : Site B u r d l) (a : Fin B) (z : Pair B) (i : Fin B) :
    Axis (fun t => loc x (a,t) z i) :=
  locAxis x (g := fun t => (((a,t),z,0),i)) (((digitAxis.right a).left (z,0)).left i)
lemma axU (x : Site B u r d l) (p : Pair B) (b i : Fin B) :
    Axis (fun t => loc x p (t,b) i) :=
  locAxis x (g := fun t => ((p,(t,b),0),i)) ((((digitAxis.left b).left 0).right p).left i)
lemma axV (x : Site B u r d l) (p : Pair B) (a i : Fin B) :
    Axis (fun t => loc x p (a,t) i) :=
  locAxis x (g := fun t => ((p,(a,t),0),i)) ((((digitAxis.right a).left 0).right p).left i)
lemma axE (x : Site B u r d l) (p z : Pair B) :
    Axis (fun t => loc x p z t) :=
  locAxis x (g := fun t => ((p,z,0),t)) (digitAxis.right _)

lemma writtenU {c : Pair B} {t : Fin B} (h : written c (t,0)) : t = 0 ∨ t = c.1 := by
  rcases h with h|h|h
  · exact .inl (congrArg Prod.fst h)
  · exact .inr (congrArg Prod.fst h)
  exact .inr (congrArg Prod.fst h)
lemma writtenV {c : Pair B} {t : Fin B} (h : written c (c.1,t)) : t = 0 ∨ t = c.2 := by
  rcases h with h|h|h
  · exact .inl (congrArg Prod.snd h)
  · exact .inl (congrArg Prod.snd h)
  exact .inr (congrArg Prod.snd h)

lemma wire (hb : 2 ≤ B) (h : Run {x | Good x} a b m H R f)
    (hv : Agrees v l R (valAt H K f)) (hw : Follows v w) (rxy : R x y)
    (z : w (loc x 0 0 1) = 0) :
    w (loc y 0 0 0) = 0 ∧
    (∀ z, written (code x y) z → w (loc x (writeF B) z 1) = 0) ∧
    (∀ z, written (code x y) z → w (loc y (eraseF B) z 0) = 0) ∧
    w (loc x (crossF B) (code x y) 1) = 0 ∧
    ∀ i, Binary i → w (loc y (crossF B) (code x y) i) = 0 := by
  obtain ⟨hx,hy,_,_,edge,ne,mul⟩ := h.link rxy
  change Good x at hx
  change Good y at hy
  have n01 := digits_ne hb
  have n10 := n01.symm
  have nw : writeF B ≠ 0 := fun h => n10 (congrArg Prod.fst h)
  have ne' : eraseF B ≠ 0 := fun h => n10 (congrArg Prod.snd h)
  have nc : crossF B ≠ 0 := fun h => n10 (congrArg Prod.fst h)
  have wc : writeF B ≠ crossF B := fun h => n01 (congrArg Prod.snd h)
  have ec : eraseF B ≠ crossF B := fun h => n01 (congrArg Prod.fst h)
  let c := code x y
  let k := K * f y
  have q : H * (K * f x) = k := by unfold k; rw [mul_left_comm,mul]
  have px : v (loc x 0 0 1) = k := by
    rw [hv.atCell _ hx _ _ _ (.port _ (.inr rfl))]
    simp [valAt,n10,q]
  have py : v (loc y 0 0 0) = k := by
    rw [hv.atCell _ hy _ _ _ (.port _ (.inl rfl))]
    simp [valAt,k]
  have W (u) (e : written c u) : v (loc x (writeF B) u 1) = -(signP u * k) := by
    rw [hv.atCell _ hx _ _ _ (.write rxy e)]
    simp [valAt,nw,wc,n10,q]
  have E (u) (e : written c u) : v (loc y (eraseF B) u 0) = -(signP u * k) := by
    rw [hv.atCell _ hy _ _ _ (.erase rxy e)]
    simp [valAt,ne',ec,k]
  have S : v (loc x (crossF B) c 1) = signP c * k := by
    rw [hv.atCell _ hx _ _ _ (.send rxy)]
    simp [valAt,nc,n10,c,code,q]
  have T : v (loc y (crossF B) c 1) = -(signP c * k) := by
    rw [hv.atCell _ hy _ _ _ (.recv rxy (.inr rfl))]
    have cy : col y ≠ col x := fun e => edge.colors ne (col_inj e.symm)
    simp [valAt,nc,n10,c,code,cy,k]
  have U : v (loc y (crossF B) c 0) = signP c * k := by
    rw [hv.atCell _ hy _ _ _ (.recv rxy (.inl rfl))]
    simp [valAt,nc,c,k]
  have hz : written c 0 := .inl rfl
  have hm : written c (c.1,0) := .inr (.inl rfl)
  have hf : written c c := .inr (.inr rfl)
  have D (t p u i) (ht : Good t) (e : v (loc t p u i) ≠ 0) :=
    (hv.only t p u i (.inl ht) e).2
  have z1 : w (loc x (writeF B) 0 1) = 0 := by
    apply pass hw (axA x 0 0 1) (i := 0) (j := 1) _ _ z
    · exact fun t e => (D x (t,0) 0 1 hx e).flags.1
    intro _
    change v (loc x 0 0 1) + v (loc x (writeF B) 0 1) = 0
    rw [px,W _ hz,signP_zero,one_mul,add_neg_cancel]
  have z2 : w (loc x (writeF B) (c.1,0) 1) = 0 := by
    apply pass hw (axU x (writeF B) 0 1) (i := 0) (j := c.1) _ _ z1
    · exact fun t e => writtenU (h.data hb rxy (.inl (D _ _ _ _ hx e)))
    intro h
    change v (loc x (writeF B) 0 1) + v (loc x (writeF B) (c.1,0) 1) = 0
    rw [W _ hz,W _ hm,signP_zero]
    simp [signP,signD,h.symm]
  have z3 : w (loc x (writeF B) c 1) = 0 := by
    apply pass hw (axV x (writeF B) c.1 1) (i := 0) (j := c.2) _ _ z2
    · exact fun t e => writtenV (h.data hb rxy (.inl (D _ _ _ _ hx e)))
    intro h
    change v (loc x (writeF B) (c.1,0) 1) + v (loc x (writeF B) c 1) = 0
    rw [W _ hm,W _ hf]
    simp [signP,signD,h.symm]
  have z4 : w (loc x (crossF B) c 1) = 0 := by
    apply pass hw (axB x 1 c 1) (i := 0) (j := 1) _ _ z3
    · exact fun t e => (D x (1,t) c 1 hx e).flags.2.1
    intro _
    change v (loc x (writeF B) c 1) + v (loc x (crossF B) c 1) = 0
    rw [W _ hf,S,neg_add_cancel]
  have z5 : w (loc y (crossF B) c 1) = 0 := by
    obtain ⟨g,i,j,ag,ei,ej⟩ := edge
    rw [← ej]
    apply pass hw (crossAxis ag (crossF B) c 1) (i := i) (j := j)
    · intro t e
      have u := (hv.only (g t) _ _ _ (.inr nc) e).2.cross hb
      apply ag.separate i j
      rw [ei,ej]
      exact u.imp col_inj col_inj
    · intro _; rw [ei,ej,S,T,add_neg_cancel]
    rwa [ei]
  have z6 : w (loc y (crossF B) c 0) = 0 := by
    apply pass hw (axE y (crossF B) c) (i := 1) (j := 0) _ _ z5
    · exact fun t e => (D _ _ _ _ hy e).flags.2.2.symm
    intro _; rw [T,U,neg_add_cancel]
  have z7 : w (loc y (eraseF B) c 0) = 0 := by
    apply pass hw (axA y 1 c 0) (i := 1) (j := 0) _ _ z6
    · exact fun t e => (D y (t,1) c 0 hy e).flags.1.symm
    intro _
    change v (loc y (crossF B) c 0) + v (loc y (eraseF B) c 0) = 0
    rw [U,E _ hf,add_neg_cancel]
  have z8 : w (loc y (eraseF B) (c.1,0) 0) = 0 := by
    apply pass hw (axV y (eraseF B) c.1 0) (i := c.2) (j := 0) _ _ z7
    · exact fun t e => (writtenV (h.data hb rxy (.inr (D _ _ _ _ hy e)))).symm
    intro h
    change v (loc y (eraseF B) c 0) + v (loc y (eraseF B) (c.1,0) 0) = 0
    rw [E _ hf,E _ hm]
    simp [signP,signD,h]
  have z9 : w (loc y (eraseF B) 0 0) = 0 := by
    apply pass hw (axU y (eraseF B) 0 0) (i := c.1) (j := 0) _ _ z8
    · exact fun t e => (writtenU (h.data hb rxy (.inr (D _ _ _ _ hy e)))).symm
    intro h
    change v (loc y (eraseF B) (c.1,0) 0) + v (loc y (eraseF B) 0 0) = 0
    rw [E _ hm,E _ hz,signP_zero]
    simp [signP,signD,h]
  refine ⟨?_,?_,?_,z4,?_⟩
  · apply pass hw (axB y 0 0 0) (i := 1) (j := 0) _ _ z9
    · exact fun t e => (D y (0,t) 0 0 hy e).flags.2.1.symm
    intro _
    change v (loc y (eraseF B) 0 0) + v (loc y 0 0 0) = 0
    rw [E _ hz,signP_zero,one_mul,py,neg_add_cancel]
  · rintro _ (rfl|rfl|rfl)
    · exact z1
    · exact z2
    exact z3
  · rintro _ (rfl|rfl|rfl)
    · exact z9
    · exact z8
    exact z7
  rintro _ (rfl|rfl)
  · exact z6
  exact z5

#print axioms wire
end GammaQ
