import Seed75
namespace Fiber75
variable {n : ℕ}

def row (z : Tab (n+1)) (t : T) : Tab n := fun x => z (Fin.cons t x)
def layers (a b c : Tab n) : Tab (n+1) :=
  fun x => ![a,b,c] (x 0) (Fin.tail x)

lemma split (z : Tab (n+1)) : ker z ↔
    (∀ x, row z 0 x + row z 1 x + row z 2 x = 0) ∧ (∀ t, ker (row z t)) := by
  have E (t : T) (x : X n) :
      line z 0 (Fin.cons t x) = row z 0 x + row z 1 x + row z 2 x := by
    simp only [line, Fin.update_cons_zero, row]
  have F (i : Fin n) (t : T) (x : X n) :
      line z i.succ (Fin.cons t x) = line (row z t) i x := by
    simp only [line, row, Fin.cons_update]
  constructor
  · intro h
    exact ⟨fun x => (E 0 x).symm.trans (h _ _),
      fun t i x => (F i t x).symm.trans (h _ _)⟩
  · rintro ⟨h,g⟩ i x
    obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => T)).surjective x
    cases i using Fin.cases with
    | zero => exact (E t y).trans (h y)
    | succ i => exact (F i t y).trans (g t i y)

lemma triple (z : Tab (n+1)) :
    norm1 z = norm1 (row z 0) + norm1 (row z 1) + norm1 (row z 2) := by
  unfold norm1
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => T)) (fun x => |z x|),
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fintype.sum_empty (fun i : Fin 0 => ∑ y : X n, |z ((Fin.consEquiv (fun _ : Fin (n+1) => T)) (i.succ.succ.succ, y))|),
    add_zero, ← add_assoc]
  rfl

lemma allRows (z : Tab (n+1)) (hz : ker z)
    (h : ∀ x, row z 0 x = 0) (g : ∀ x, row z 1 x = 0) : ∀ x, z x = 0 := by
  intro x
  obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => T)).surjective x
  change row z t y = 0
  fin_cases t
  · exact h y
  · exact g y
  · change row z 2 y = 0
    simpa only [h,g,zero_add] using ((split z).mp hz).1 y

/-- A primitive circuit generates its supported integral kernel. -/
def primitiveCircuit (a : Tab n) : Prop :=
  ker a ∧ a ≠ 0 ∧ ∀ z : Tab n, ker z → (∀ x, a x = 0 → z x = 0) →
    ∃ t : ℤ, ∀ x, z x = t * a x

lemma ofRigid {a : Tab n} {u : X n} (ha : rigid a u) : primitiveCircuit a := by
  refine ⟨ha.1, fun h => ?_, ?_⟩
  · have := ha.2.1
    simp [h] at this
  intro z hz h0
  let d : Tab n := fun x => z x - z u * a x
  have hd : ker d := by
    intro i x
    have H := hz i x
    have G := ha.1 i x
    unfold line at H G ⊢
    unfold d
    linear_combination H - z u * G
  exact ⟨z u, fun x => sub_eq_zero.mp (ha.2.2 d hd
    (fun y hy => by simp [d,hy,h0 y hy]) (by simp [d,ha.2.1]) x)⟩

lemma flipCircuit (a : Tab n) (u v : X n) (ha : primitiveCircuit a) :
    ∃ b : Tab n, primitiveCircuit b ∧ b v = a u ∧ b u = a v ∧ norm1 b = norm1 a := by
  let e (i : Fin n) := Equiv.swap (u i) (v i)
  let p : X n ≃ X n := Equiv.piCongrRight e
  have uv : p u = v := by funext i; exact Equiv.swap_apply_left _ _
  have vu : p v = u := by funext i; exact Equiv.swap_apply_right _ _
  have inv (x : X n) : p (p x) = x := by
    funext i
    exact Equiv.swap_apply_self _ _ _
  have perm (f : Tab n) (hf : ker f) : ker (f ∘ p) := by
    intro i x
    have H (t : T) : p (Function.update x i t) = Function.update (p x) i (e i t) := by
      funext j
      change e j (Function.update x i t j) = _
      by_cases ji : j = i
      · subst j; simp
      simp only [Function.update_of_ne ji]
      rfl
    have G (g : Tab n) (y : X n) : line g i y = ∑ t : T, g (Function.update y i t) := by
      simp [line, Fin.sum_univ_succ, add_assoc]
    rw [G]
    simp only [Function.comp_apply,H]
    rw [Equiv.sum_comp (e i) (fun t => f (Function.update (p x) i t)), ← G]
    exact hf _ _
  refine ⟨a ∘ p, ⟨perm a ha.1, ?_, ?_⟩, by simp [vu], by simp [uv],
    Equiv.sum_comp p (fun x => |a x|)⟩
  · intro h
    exact ha.2.1 (funext fun x => by simpa [inv] using congrFun h (p x))
  intro z hz h0
  obtain ⟨t,ht⟩ := ha.2.2 (z ∘ p) (perm z hz)
    (fun y hy => h0 (p y) (by rwa [Function.comp_apply, inv]))
  exact ⟨t,fun x => by simpa [inv] using ht (p x)⟩

lemma flip (a : Tab n) (u v : X n) (ha : rigid a u) :
    ∃ b : Tab n, rigid b v ∧ b u = a v ∧ norm1 b = norm1 a := by
  obtain ⟨b,hb,hv,hu,hn⟩ := flipCircuit a u v (ofRigid ha)
  rw [ha.2.1] at hv
  refine ⟨b,⟨hb.1,hv,?_⟩,hu,hn⟩
  intro z hz h0 h1 x
  obtain ⟨t,ht⟩ := hb.2.2 z hz h0
  have h : t = 0 := by simpa [hv,h1] using (ht v).symm
  simp [ht,h]

theorem square : Square := by
  intro n a u v ha
  obtain ⟨b,hb,bu,bn⟩ := flip a u v ha
  let d := a v
  let c : Tab n := fun x => -(d * b x)
  let e : Tab n := fun x => d * b x - a x
  let z := layers a c e
  have kz : ker z := by
    apply (split _).mpr
    constructor
    · intro x
      change a x + -(d * b x) + (d * b x - a x) = 0
      ring
    intro t i x
    have A := ha.1 i x
    have B := hb.1 i x
    unfold line at A B
    fin_cases t
    · exact A
    · change line c i x = 0
      unfold line c
      linear_combination -d * B
    · change line e i x = 0
      unfold line e
      linear_combination d * B - A
  refine ⟨z,Fin.cons 0 u,Fin.cons 1 u,⟨kz,ha.2.1,?_⟩,?_,?_⟩
  · intro h kh sub hu
    obtain ⟨sum,ks⟩ := (split h).mp kh
    have L := ha.2.2 _ (ks 0) (fun x hx => sub (Fin.cons 0 x) hx) hu
    have R : ∀ x, row h 1 x = 0 := by
      apply hb.2.2 _ (ks 1)
      · intro x hx
        apply sub
        change -(d * b x) = 0
        rw [hx,mul_zero,neg_zero]
      have K : row h 2 v = 0 := by
        apply sub
        change d * b v - a v = 0
        rw [hb.2.1,mul_one,sub_self]
      simpa only [L,K,zero_add,add_zero] using sum v
    exact allRows h kh L R
  · change |-(a v * b u)| = _
    rw [bu,abs_neg,abs_mul,pow_two]
  · have H : norm1 c = |d| * norm1 a := by
      rw [← bn]
      simp only [norm1,c,abs_neg,abs_mul,Finset.mul_sum]
    have I : norm1 c ≤ norm1 a + norm1 e := by
      unfold norm1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      have h := abs_add_le (a x) (e x)
      rw [show a x + e x = -(c x) by unfold e c; ring, abs_neg] at h
      exact h
    rw [triple]
    change 2 * |d| * norm1 a ≤ norm1 a + norm1 c + norm1 e
    linarith

lemma edge {p q : Tab n} (hne : p ≠ q) (two : ∀ t, fiber p t ↔ t = p ∨ t = q)
    (M : Set (Tab n)) (hm : connects M) : q - p ∈ M ∨ p - q ∈ M := by
  by_contra bad
  have H (t : Tab n) (ht : Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧
      (y - x ∈ M ∨ x - y ∈ M)) p t) : t = p := by
    induction ht with
    | refl => rfl
    | @tail x y _ e ih =>
      rcases (two y).mp e.2.1 with h|h
      · exact h
      · exact (bad (by rw [← h, ← ih]; exact e.2.2)).elim
  exact hne (H q (hm p q ((two p).mpr (.inl rfl)) ((two q).mpr (.inr rfl)))).symm

lemma dk {p q : Tab n} (h : fiber p q) : ker (q - p) := by
  intro i x
  simp only [line,Pi.sub_apply]
  have E := h.2 i x
  unfold line at E
  linarith

/-- Keep the permutation of the two occupied layers as part of the witness. -/
theorem primitiveLift (a : Tab n) (hn : 0 < n) (ha : primitiveCircuit a) :
    ∃ p q : Tab (n+1), forced p q ∧ norm1 (q - p) = 2 * norm1 a ∧
      ∃ e : Equiv.Perm (X (n+1)), ∀ x, p (e x) = q x := by
  let l : Tab n := fun x => max (-a x) 0
  let r : Tab n := fun x => max (a x) 0
  let p := layers l r 0
  let q := layers r l 0
  have D (x : X n) : r x - l x = a x := by unfold r l; omega
  have np : ∀ x, 0 ≤ p x := by
    intro x
    obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => T)).surjective x
    change row p t y ≥ 0
    fin_cases t
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_rfl
  have nq : ∀ x, 0 ≤ q x := by
    intro x
    obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => T)).surjective x
    change row q t y ≥ 0
    fin_cases t
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact le_rfl
  have dis (x : X (n+1)) : p x = 0 ∨ q x = 0 := by
    obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => T)).surjective x
    change row p t y = 0 ∨ row q t y = 0
    fin_cases t
    · change l y = 0 ∨ r y = 0
      unfold l r; omega
    · change r y = 0 ∨ l y = 0
      unfold l r; omega
    · exact .inl rfl
  obtain ⟨u,hu⟩ : ∃ u, a u ≠ 0 := Function.ne_iff.mp ha.2.1
  have hne : p ≠ q := by
    intro h
    have H : l u = r u := congrFun h (Fin.cons 0 u)
    exact hu (by rw [← D u,H,sub_self])
  have f0 : row (q-p) 0 = a := funext D
  have f1 : row (q-p) 1 = -a := by
    funext x
    change l x - r x = -a x
    rw [← D x,neg_sub]
  have f2 : row (q-p) 2 = 0 := by
    funext x
    exact sub_self (0:ℤ)
  have cq : fiber p q := by
    have K : ker (q-p) := by
      apply (split _).mpr
      constructor
      · simp [f0,f1,f2]
      intro t
      fin_cases t
      · change ker (row (q-p) 0)
        rw [f0]; exact ha.1
      · change ker (row (q-p) 1)
        rw [f1]
        intro i x
        have h := ha.1 i x
        unfold line at h ⊢
        simp only [Pi.neg_apply]
        linarith
      · change ker (row (q-p) 2)
        rw [f2]
        simp [ker,line]
    refine ⟨nq,fun i x => ?_⟩
    have e := K i x
    simp only [line,Pi.sub_apply] at e ⊢
    linarith
  have two (t : Tab (n+1)) : fiber p t ↔ t = p ∨ t = q := by
    constructor
    · intro ft
      have g (i : T) (x : X n) : 0 ≤ row t i x := ft.1 _
      have s (x : X n) : row t 0 x + row t 1 x + row t 2 x = l x + r x := by
        have h := ((split _).mp (dk ft)).1 x
        change (row t 0 x - l x) + (row t 1 x - r x) + (row t 2 x - 0) = 0 at h
        linarith
      have z (x : X n) : row t 2 x = 0 := by
        let i : Fin n := ⟨0,hn⟩
        have h := ft.2 i.succ (Fin.cons 2 x)
        unfold line at h
        simp only [← Fin.cons_update] at h
        change row t 2 (Function.update x i 0) + row t 2 (Function.update x i 1) +
          row t 2 (Function.update x i 2) = (0:ℤ) + 0 + 0 at h
        have aux (b : T) := g 2 (Function.update x i b)
        have H (b : T) : row t 2 (Function.update x i b) = 0 := by
          have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> decide
          rcases hb with rfl|rfl|rfl <;> linarith only [h,aux 0,aux 1,aux 2]
        simpa using H (x i)
      obtain ⟨c,hc⟩ := ha.2.2 _ (((split _).mp (dk ft)).2 0) (by
        intro x hx
        have sx := s x
        have lx : l x = 0 := by simp [l,hx]
        have rx : r x = 0 := by simp [r,hx]
        change row t 0 x - l x = 0
        linarith [g 0 x,g 1 x,g 2 x])
      have eq (x) : row t 0 x - l x = c * a x := hc x
      have choice : c = 0 ∨ c = 1 := by
        have hs := s u
        have he := eq u
        have g0 := g 0 u
        have g1 := g 1 u
        have g2 := g 2 u
        unfold l r at hs
        unfold l at he
        by_contra bad
        rcases lt_or_gt_of_ne hu with h|h
        · rw [max_eq_left (by omega), max_eq_right (by omega)] at hs
          rw [max_eq_left (by omega)] at he
          rcases (show c ≤ -1 ∨ 2 ≤ c by omega) with h'|h' <;> nlinarith
        · rw [max_eq_right (by omega), max_eq_left (by omega)] at hs
          rw [max_eq_right (by omega)] at he
          rcases (show c ≤ -1 ∨ 2 ≤ c by omega) with h'|h' <;> nlinarith
      have ident (b : Tab (n+1)) (fb : fiber p b)
          (b2 : row b 2 = 0) (h : ∀ x, row t 0 x = row b 0 x) : t = b := by
        have diff : ker (t-b) := dk (p:=b) ⟨ft.1,fun i x => (ft.2 i x).trans (fb.2 i x).symm⟩
        have L (x) : row (t-b) 0 x = 0 := sub_eq_zero.mpr (h x)
        have R (x) : row (t-b) 1 x = 0 := by
          have z2 : row (t-b) 2 x = 0 := by
            change row t 2 x - row b 2 x = 0
            rw [z,b2]; rfl
          simpa only [L,z2,zero_add,add_zero] using ((split _).mp diff).1 x
        exact funext fun x => sub_eq_zero.mp (allRows _ diff L R x)
      rcases choice with h|h
      · left
        apply ident p ⟨np,fun _ _ => rfl⟩ rfl
        intro x
        change row t 0 x = l x
        simpa [h,sub_eq_zero] using eq x
      · right
        apply ident q cq rfl
        intro x
        change row t 0 x = r x
        have hx := eq x
        rw [h,one_mul] at hx
        linarith [D x]
    · rintro (rfl|rfl)
      · exact ⟨np,fun _ _ => rfl⟩
      · exact cq
  refine ⟨p,q,⟨hne,dis,two,edge hne two⟩,?_,?_⟩
  · rw [triple,f0,f1,f2]
    simp [norm1,two_mul]
  · let join := Fin.consEquiv (fun _ : Fin (n+1) => T)
    let swap := Equiv.prodCongr (Equiv.swap (0 : T) 1) (Equiv.refl (X n))
    refine ⟨join.symm.trans (swap.trans join), ?_⟩
    intro x
    obtain ⟨⟨t,y⟩,rfl⟩ := join.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change row p (Equiv.swap (0 : T) 1 t) y = row q t y
    fin_cases t <;> rfl

theorem lift : Lift := by
  intro n a u hn ha
  obtain ⟨p,q,h,e,_⟩ := primitiveLift a hn (ofRigid ha)
  exact ⟨p,q,h,e⟩

theorem five : Five := by
  obtain ⟨a,u,_,ha,_,hn⟩ := seed
  obtain ⟨p,q,h,e⟩ := lift 4 a u (by decide) ha
  exact ⟨p,q,h,by rw [e,hn]; decide⟩

lemma iter (r : ℕ) : ∃ (a : Tab (r+4)) (u v : X (r+4)),
    rigid a u ∧ |a v| = 8^(2^r) ∧ 25 * 2^r * 8^(2^r) ≤ norm1 a := by
  induction r with
  | zero =>
    obtain ⟨a,u,v,h,d,m⟩ := seed
    exact ⟨a,u,v,h,by norm_num [d],by norm_num [m]⟩
  | succ r ih =>
    obtain ⟨a,u,v,h,d,m⟩ := ih
    obtain ⟨b,s,t,hb,db,mb⟩ := square _ a u v h
    refine ⟨b,s,t,hb,?_,?_⟩
    · rw [db,d,pow_succ (2:ℕ),pow_mul]
    apply le_trans _ mb
    rw [d]
    calc
      _ = 2 * (8:ℤ)^(2^r) * (25 * 2^r * 8^(2^r)) := by
        rw [pow_succ (2:ℕ),pow_mul, pow_succ (2:ℤ)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left m (by positivity)

/-- The forced endpoints have the same multiset of cell counts at every stage. -/
theorem growth_with_swap (r : ℕ) :
    ∃ p q : Tab (r+5), forced p q ∧
      2 * (25 * 2^r * 8^(2^r)) ≤ norm1 (q - p) ∧
      ∃ e : Equiv.Perm (X (r+5)), ∀ x, p (e x) = q x := by
  obtain ⟨a,u,_,ha,_,lb⟩ := iter r
  obtain ⟨p,q,h,e,swap⟩ := primitiveLift a (by omega) (ofRigid ha)
  refine ⟨p,q,h,?_,swap⟩
  rw [e]
  exact mul_le_mul_of_nonneg_left lb (by decide)

theorem growth : Growth := by
  intro r
  obtain ⟨p,q,h,b,_⟩ := growth_with_swap r
  exact ⟨p,q,h,b⟩

#print axioms split
#print axioms triple
#print axioms allRows
#print axioms flip
#print axioms square
#print axioms edge
#print axioms dk
#print axioms primitiveLift
#print axioms primitiveCircuit
#print axioms ofRigid
#print axioms flipCircuit
#print axioms lift
#print axioms five
#print axioms iter
#print axioms growth_with_swap
#print axioms growth
/- Adapted (generalized the lift to primitive circuits) from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/
#print axioms row
#print axioms layers

end Fiber75
