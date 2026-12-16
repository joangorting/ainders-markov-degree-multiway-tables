import GammaDensePrefix

/-! Local four-edge links between consecutive multiplications. -/
noncomputable section
namespace Gamma.Dense

def channel (c : Bool) : Help := if c then (1,0) else (0,1)
def Used (h : Help) := h = 0 ∨ ∃ c, h = channel c
lemma channel_edge (c : Bool) : Edge (0 : Help) (channel c) := by
  cases c
  · exact (bitEdge 0 1).right 0
  exact (bitEdge 0 1).left 0
lemma channel_ne (c : Bool) : channel c ≠ 0 := by cases c <;> decide
lemma channel_inj : Function.Injective channel := by
  intro i j
  cases i <;> cases j <;> decide

variable {u r d n H : ℕ} {l : Fin n} {U : Q u} {T : Q r}
def first (U : Q u) (T : Q r) (l : Fin n) : Layer u r d n :=
  pos l (corner U T l l.val) 0 0
def last (U : Q u) (T : Q r) (l : Fin n) : Layer u r d n :=
  pos l (corner U T l (l.val+1)) 0 1
def level (u r d n H j : ℕ) : ℚ := (H:ℚ) ^ (j * mult u r d n)
abbrev Data (u r d : ℕ) {n : ℕ} (l : Fin n) := Site u r d l → Help → Bit → ℚ
def Agrees (v : Layer u r d n → ℚ) (A : Data u r d l) :=
  ∀ x, Good x → ∀ h, Used h → ∀ b, v (pos l x h b) = A x h b

lemma slot {U' T'} (hu : Trail {x | x ≠ 0} U U' (2^u-1))
    (ht : Trail {x | x ≠ 0} T T' (2^r-1)) (l : Fin n) (H d : ℕ) :
    ∃ A : Data u r d l, ∀ v, Agrees v A →
      (∀ x, Good x → v (pos l x 0 1) = H * v (pos l x 0 0)) ∧
      v (first U T l) = level u r d n H l.val ∧
      v (last U T l) = level u r d n H (l.val+1) ∧
      ∀ w, Keeps v w → Ports w H → w (first U T l) = 0 →
        ∀ x, Good x → ∀ h, Used h → ∀ b, w (pos l x h b) = 0 := by
  let path := slotPath (d := d) U T hu ht l
  obtain ⟨f,c,fa,_,fb,run⟩ := path.run H true
  let K := level u r d n H l.val
  let A : Data u r d l := fun x h b =>
    if (if h = 0 then b = 1 else h = channel (c x)) then H * (K * f x) else K * f x
  refine ⟨A,fun v hv => ?_⟩
  have P (x) (hx : Good x) : v (pos l x 0 0) = K * f x := by
    rw [hv x hx _ (.inl rfl)]; simp [A]
  have Q (x) (hx : Good x) : v (pos l x 0 1) = H * (K * f x) := by
    rw [hv x hx _ (.inl rfl)]; simp [A]
  have B (x) (hx : Good x) (q b) :
      v (pos l x (channel q) b) = if q = c x then H * (K * f x) else K * f x := by
    rw [hv x hx _ (.inr ⟨q,rfl⟩)]
    simp [A,channel_ne,channel_inj.eq_iff]
  refine ⟨fun x hx => by rw [P _ hx,Q _ hx],?_,?_,?_⟩
  · unfold first; rw [P _ path.ends.1,fa,mul_one]
  · unfold last
    rw [Q _ path.ends.2.1,mul_left_comm,fb]
    unfold K level
    rw [add_mul,one_mul,pow_add]
  intro w hw pw wa
  have box (x) (hx : Good x) (q b) : w (pos l x (channel q) b) =
      if q = c x then w (pos l x 0 1) else w (pos l x 0 0) := by
    have same (j) : w (pos l x (channel q) b) = w (pos l x (channel q) j) :=
      posEdge x ((bitEdge b j).right _) v w hw (by rw [B _ hx,B _ hx])
    split <;> rename_i eq
    · rw [same 1]
      exact posEdge x ((channel_edge q).symm.left 1) v w hw (by rw [B _ hx,Q _ hx,ite_eq_left eq])
    rw [same 0]
    exact posEdge x ((channel_edge q).symm.left 0) v w hw (by rw [B _ hx,P _ hx,ite_eq_right eq])
  have zero := run (fun x => w (pos l x 0 0)) wa (by
    intro x hx y hy e ne step wx
    have link := wireEdge e (channel (c x)) 0 v w hw (by
      rw [B _ hx,B _ hy,ite_eq_left rfl,ite_eq_right ne,mul_left_comm,step])
    rw [box _ hx,box _ hy,ite_eq_left rfl,ite_eq_right ne,pw _ _ hx,wx,mul_zero] at link
    exact link.symm)
  intro x hx h hh b
  have out : w (pos l x 0 1) = 0 := by rw [pw _ _ hx,zero _ hx,mul_zero]
  rcases hh with rfl|⟨q,rfl⟩
  · fin_cases b
    · exact zero _ hx
    exact out
  rw [box _ hx,out,zero _ hx,ite_self]

lemma sameSlot {k : Fin n} {x : Site u r d l} {y : Site u r d k}
    {h h' b b'} (hy : Good y) (e : pos l x h b = pos k y h' b') : l = k := by
  by_contra ne
  have E := congrArg (fun z : Layer u r d n => (z.2.2 l).1) e
  simp only [pos,fill_at,mark,fill_ne _ _ ne] at E
  exact hy.2 ⟨l,ne⟩ E.symm

lemma sameSite {x y : Site u r d l} {h h' b b'} (e : pos l x h b = pos l y h' b') :
    x = y ∧ h = h' ∧ b = b' := by
  have w := congrArg (fun z : Layer u r d n => z.2.2) e
  have a := congrFun w l
  have c := congrArg (fun z => Bulk.drop z l) w
  simp only [pos,fill_at,drop_fill,mark,Prod.mk.injEq,true_and] at a c
  exact ⟨Prod.ext (congrArg (fun z : Layer u r d n => z.1) e) (Prod.ext (congrArg (fun z : Layer u r d n => z.2.1) e)
    (Prod.ext a.1 c)),a.2⟩
end Gamma.Dense
