import QLinks
noncomputable section
namespace GammaQ
variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r} {l k : Fin n}
  {R : Graph B u r d n} {A : ∀ l : Fin n, Data B u r d l} {H : ℚ}
  {v w : Layer B u r d n → ℚ}

omit [NeZero B] in
lemma along {a b : Q B u} (e : Edge a b) (hw : Follows v w) (F : Q B u → Layer B u r d n)
    (ax : ∀ p : Fin B → Q B u, Axis p → Axis (fun t => F (p t)))
    (iso : ∀ t, v (F t) ≠ 0 → t = a ∨ t = b) (eq : v (F a) + v (F b) = 0)
    (z : w (F a) = 0) : w (F b) = 0 := by
  obtain ⟨p,i,j,ag,rfl,rfl⟩ := e
  exact pass hw (ax p ag) (i := i) (j := j)
    (fun t h => (iso _ h).imp (fun h => ag.injective h) (fun h => ag.injective h)) (fun _ => eq) z

lemma guardAxis (a : Q B u) (T : Q B r) (i : Fin B) :
    Axis (fun t : Fin B => (a,T,((0 : Pair B),(0 : Pair B),t),i)) :=
  ((((digitAxis.right (0 : Pair B)).right (0 : Pair B)).left i).right T).right a

lemma throughBridge (hb : 2 ≤ B) (hu : U ≠ 0) (edge : Edge 0 U) (hv : Layout U T R A H v)
    (hw : Follows v w) (nx : k.val = l.val+1)
    (out : v (last U T l) = level B u r d n H (l.val+1))
    (inp : v (first U T k) = level B u r d n H k.val)
    (z : w (last U T l) = 0) :
    w (first U T k) = 0 ∧ ∀ a b g h, Stage U a b g h → w (bar U T l k a b g h) = 0 := by
  have ne : k ≠ l := by omega
  let F := bar (d := d) U T l k
  let L := level B u r d n H k.val
  have n10 := (digits_ne hb).symm
  have S := hv.bridge l k nx
  have v0 : v (F 0 U 0 0) = L := by unfold F L; rw [bar_start nx,out,nx]
  have v1 : v (F 0 U 1 0) = -L := by
    exact (S _ _ _ _ (.inl ⟨rfl,rfl,rfl,rfl⟩)).trans (by simp [polarity,hu,L])
  have v2 : v (F 0 0 1 0) = L :=
    (S _ _ _ _ (.inr (.inl ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩))).trans (by simp [polarity,L])
  have v3 : v (F 0 0 1 1) = -L :=
    (S _ _ _ _ (.inr (.inl ⟨rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩))).trans (by simp [polarity,n10,L])
  have v4 : v (F 0 0 0 1) = L :=
    (S _ _ _ _ (.inr (.inl ⟨rfl,rfl,.inr (.inr ⟨rfl,rfl⟩)⟩))).trans (by simp [polarity,L])
  have v5 : v (F U 0 0 1) = -L :=
    (S _ _ _ _ (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))).trans (by simp [polarity,hu,L])
  have v6 : v (F U 0 0 0) = L := by unfold F; rw [bar_stop nx,inp]
  have left (b h t) (e : v (F 0 b t h) ≠ 0) : Binary t := by
    have H := (hv.cover _ e).guardLine hu l (by simp [F,bar,outer])
    simpa [gamma,F,bar] using H
  have right (a g t) (e : v (F a 0 g t) ≠ 0) : Binary t := by
    have H := (hv.cover _ e).guardLine hu k (by simp [F,bar,outer,ne])
    simpa [gamma,F,bar,ne] using H
  have z0 : w (F 0 U 0 0) = 0 := by unfold F; rwa [bar_start nx]
  have z1 : w (F 0 U 1 0) = 0 :=
    pass hw (barL U T l k (fun _ => 0) U id 0 (guardAxis 0 T 1)) (i := 0) (j := 1)
      (left _ _) (fun _ => by change v (F 0 U 0 0) + v (F 0 U 1 0) = 0; rw [v0,v1,add_neg_cancel]) z0
  have z2 : w (F 0 0 1 0) = 0 := by
    apply along edge.symm hw (fun t => F 0 t 1 0) _ _ _ z1
    · exact fun p hp => barR U T ne 0 p 1 (fun _ => 0) (hp.left _)
    · intro t h
      have E := (hv.cover _ h).outerLine hb k (.inr ⟨l,by simp [F,bar,outer,gamma]⟩)
      simpa [F,bar,outer,ne] using E.symm
    rw [v1,v2,neg_add_cancel]
  have z3 : w (F 0 0 1 1) = 0 :=
    pass hw (barR U T ne 0 (fun _ => 0) 1 id (guardAxis 0 T 0)) (i := 0) (j := 1)
      (right _ _) (fun _ => by change v (F 0 0 1 0) + v (F 0 0 1 1) = 0; rw [v2,v3,add_neg_cancel]) z2
  have z4 : w (F 0 0 0 1) = 0 :=
    pass hw (barL U T l k (fun _ => 0) 0 id 1 (guardAxis 0 T 1)) (i := 1) (j := 0)
      (fun t h => (left _ _ t h).symm)
      (fun _ => by change v (F 0 0 1 1) + v (F 0 0 0 1) = 0; rw [v3,v4,neg_add_cancel]) z3
  have z5 : w (F U 0 0 1) = 0 := by
    apply along edge hw (fun t => F t 0 0 1) _ _ _ z4
    · exact fun p hp => barL U T l k p 0 (fun _ => 0) 1 (hp.left _)
    · intro t h
      have E := (hv.cover _ h).outerLine hb l (.inr ⟨k,by simp [F,bar,outer,gamma,ne]⟩)
      simpa [F,bar,outer] using E
    rw [v4,v5,add_neg_cancel]
  have z6 : w (F U 0 0 0) = 0 :=
    pass hw (barR U T ne U (fun _ => 0) 0 id (guardAxis 0 T 0)) (i := 1) (j := 0)
      (fun t h => (right _ _ t h).symm)
      (fun _ => by change v (F U 0 0 1) + v (F U 0 0 0) = 0; rw [v5,v6,neg_add_cancel]) z5
  refine ⟨by rwa [← bar_stop nx],?_⟩
  rintro _ _ _ _ (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl,rfl⟩)
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  exact z5

lemma gate_clear (hb : 2 ≤ B) (hu : U ≠ 0) (hv : Layout U T R A H v) (l : Fin n) (j i t)
    (e : v (gate U T l j i t) ≠ 0) : t = 0 ∨ t = U := by
  have h := (hv.cover _ e).outerLine hb l (.inl (by
    intro k hk
    simpa [gate,outer,fill_ne _ _ hk,Bulk.drop,pattern,ordinary] using hu))
  simpa [gate,outer] using h

#print axioms throughBridge
end GammaQ
