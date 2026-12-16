import QBridge
/- The open chain. Propagation stops after resetting all but the first end digit. -/
noncomputable section
namespace GammaQ
variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r}
  {R : Graph B u r d n} {A : ∀ l : Fin n, Data B u r d l} {H : ℚ}
  {v w : Layer B u r d n → ℚ}

lemma tailStep (hb : 2 ≤ B) (Z : ℚ) (j : ℕ) (hj : 0 < j) :
    tailVal B Z 0 (j+1) + tailVal B Z 0 j = 0 := by
  by_cases e : j%2 = 0
  · simp [tailVal,sw,e,show (j+1)%2 ≠ 0 by omega,hj.ne',(digits_ne hb).symm]
  simp [tailVal,sw,e,show (j+1)%2 = 0 by omega,hj.ne',(digits_ne hb).symm]

lemma throughTail (hb : 2 ≤ B) (hu : U ≠ 0) (hn : 0 < n) (hv : Layout U T R A H v)
    (hw : Follows v w) (wa : w (plain U T 0 0) = 0) (z : w (plain U T (sw B n) n) = 0)
    (j : ℕ) (hj : j ≤ n) : w (plain U T 0 j) = 0 := by
  have tn : w (plain U T 0 n) = 0 := by
    have ax : Axis (fun c => (plain U T c n : Layer B u r d n)) := digitAxis.left _
    apply pass hw ax (i := sw B n) (j := 0) _ _ z
    · intro t h
      have g := ((hv.cover _ h).noP (fun _ => hu)).simple ⟨0,hn⟩
      have b : Binary t := g.2.2
      by_cases e : sw B n = 0
      · have : t = 0 := by
          rcases (hv.cover _ h).noP (fun _ => hu) with ⟨_,_,eq⟩|eq
          · exact congrArg Prod.fst eq
          exact (congrArg Prod.fst eq).trans e
        exact .inr this
      have e' : sw B n = 1 := by unfold sw at *; split at e <;> simp_all
      rw [e']
      exact b.symm
    intro ne
    rw [hv.tip,hv.tail n le_rfl]
    simp [tailVal,ne,hn.ne']
  by_cases h : j = 0
  · subst j; exact wa
  refine Nat.decreasingInduction' (P := fun i => w (plain U T 0 i) = 0) ?_ hj tn
  intro i hi ji zi
  let l : Fin n := ⟨i,hi⟩
  have e : w (reset U T l 1) = 0 := by rw [reset_one]; exact zi
  change w (plain U T 0 l.val) = 0
  rw [← reset_zero]
  apply pass hw (reset_axis U T l) (i := 1) (j := 0) _ _ e
  · intro t ht
    have g := (((hv.cover _ ht).noP (fun _ => hu)).simple l).2.1
    have h : Binary t := by simpa [ends,reset,ordinary] using g
    exact h.symm
  intro _
  rw [reset_one,reset_zero,hv.tail _ hi,hv.tail _ hi.le]
  exact tailStep hb _ i (by omega)

def Ordered (U : Q B u) (T : Q B r) (R : Graph B u r d n)
    (v : Layer B u r d n → ℚ) :=
  ∀ w, Follows v w → Accept w → w (plain U T 0 0) = 0 → ∀ z, Occupied U T R z → w z = 0

def ChainStep (v : Layer B u r d n → ℚ) (x y) := WirePair v x y ∨ GainStep x y

lemma Ordered.reachable {H : ℚ} (h : Ordered U T R v) (p : Ports v H)
    (a : v (plain U T 0 0) = 1) (nz : H ≠ 0) :
    ∀ z, Occupied U T R z → v z ≠ 0 ∧
      Relation.ReflTransGen (ChainStep v) (plain U T 0 0) z := by
  classical
  let P (z) := v z ≠ 0 ∧ Relation.ReflTransGen (ChainStep v) (plain U T 0 0) z
  let w (z) : ℚ := if P z then 0 else 1
  have E (z) : w z = 0 ↔ P z := by simp [w]
  have hw : Follows v w := by
    intro g i j ax ne c eq zi
    obtain ⟨hi,reach⟩ := (E _).mp zi
    exact (E _).mpr ⟨fun z => hi (by rwa [z,add_zero] at eq),
      reach.tail (.inl (c.exact_pair ax ne eq hi))⟩
  have pw : Accept w := by
    intro l s hs z
    obtain ⟨hi,reach⟩ := (E _).mp z
    exact (E _).mpr ⟨by rw [p l s hs]; exact mul_ne_zero nz hi,
      reach.tail (.inr ⟨l,s,hs,rfl,rfl⟩)⟩
  have wa : w (plain U T 0 0) = 0 := (E _).mpr ⟨by rw [a]; norm_num,.refl⟩
  exact fun z e => (E _).mp (h w hw pw wa z e)

lemma chain (hb : 2 ≤ B) {U' T'} (edge : Edge 0 U) (hu : Trail {x | x ≠ 0} U U' (B^u-1))
    (ht : Trail {x | x ≠ 0} T T' (B^r-1)) (hn : 0 < n) (H : ℚ) (d : ℕ) :
    ∃ (R : Graph B u r d n) (v : Layer B u r d n → ℚ),
      Ports v H ∧ Ordered U T R v ∧
      v (plain U T 0 0) = 1 ∧ v (plain U T 0 1) = level B u r d n H n ∧
      ∀ z, v z ≠ 0 → Occupied U T R z := by
  choose R A spec using fun l : Fin n => slot hb hu ht l H d
  obtain ⟨v,hv⟩ := layout hb hu.ends.1 hn T R A H
  have P (l) := spec l v (hv.agree l)
  have f (l) := (P l).2.1
  have g (l) := (P l).2.2.1
  have start : v (plain U T 0 0) = 1 := (hv.tail 0 (Nat.zero_le _)).trans (by simp [tailVal])
  refine ⟨R,v,fun l => (P l).1,?_,start,?_,hv.cover⟩
  · intro w hw pw wa
    have run (l : Fin n) := (P l).2.2.2 w hw pw
    have finish (l : Fin n) (z : w (first U T l) = 0) : w (last U T l) = 0 :=
      run l z _ (slotPath hb U T hu ht l).ends.2.1 _ _ _ (.port _ (.inr rfl))
    have cross (l k : Fin n) (nx : k.val = l.val+1) (z : w (last U T l) = 0) :=
      throughBridge hb hu.ends.1 edge hv hw nx (g l) (f k) z
    have begin0 (j : ℕ) (hj : j < n) : w (first U T ⟨j,hj⟩) = 0 := by
      induction j with
      | zero =>
        let l : Fin n := ⟨0,hj⟩
        apply along edge.symm hw (gate U T l l.val 0) (fun _ => gate_axis _ _ _ _ _)
          (fun t h => (gate_clear hb hu.ends.1 hv _ _ _ t h).symm)
        · rw [gate_start rfl,start]
          change 1 + v (first U T l) = 0
          rw [f]; simp [level,l]
        rwa [gate_start rfl]
      | succ j ih =>
        let l : Fin n := ⟨j,by omega⟩
        exact (cross l ⟨j+1,hj⟩ rfl (finish l (ih _))).1
    have F (l : Fin n) : w (first U T l) = 0 := begin0 _ l.isLt
    have G (l : Fin n) := finish l (F l)
    have tip0 : w (plain U T (sw B n) n) = 0 := by
      let l : Fin n := ⟨n-1,by omega⟩
      have e : l.val+1 = n := by unfold l; simp; omega
      rw [← gate_end e]
      apply along edge hw (gate U T l (l.val+1) 1) (fun _ => gate_axis _ _ _ _ _)
        (gate_clear hb hu.ends.1 hv _ _ _) _ (G l)
      rw [gate_end e,hv.tip]
      change v (last U T l) + _ = 0
      rw [g,e,add_neg_cancel]
    intro z hz
    rcases hz with ⟨l,x,p,c,i,hx,hh,rfl⟩|⟨l,k,nx,a,b,t,j,s,rfl⟩|⟨j,hj,rfl⟩|rfl
    · exact run _ (F l) x hx p c i hh
    · exact (cross l k nx (G l)).2 _ _ _ _ s
    · exact throughTail hb hu.ends.1 hn hv hw wa tip0 j hj
    exact tip0
  rw [hv.tail 1 hn]
  simp [tailVal,sw,(digits_ne hb).symm]

lemma Ordered.circuit {v : Layer B u r d n → ℚ} (h : Ordered U T R v)
    (cover : ∀ z, v z ≠ 0 → Occupied U T R z) (H : ℚ) : Circuit v (plain U T 0 0) H := by
  intro w hw pw wa
  funext z
  by_cases e : v z = 0
  · exact hw.zero z e
  exact h w hw.follows pw.accept wa z (cover _ e)

theorem exact_chain (hb : 2 ≤ B) {U' T'} (edge : Edge 0 U)
    (hu : Trail {x | x ≠ 0} U U' (B^u-1)) (ht : Trail {x | x ≠ 0} T T' (B^r-1))
    (hn : 0 < n) (H : ℚ) (nz : H ≠ 0) (d : ℕ) :
    ∃ (R : Graph B u r d n) (v : Layer B u r d n → ℚ),
      Ports v H ∧ Circuit v (plain U T 0 0) H ∧
      v (plain U T 0 0) = 1 ∧ v (plain U T 0 1) = level B u r d n H n ∧
      (∀ z, v z ≠ 0 ↔ Occupied U T R z) ∧
      (∀ z, Occupied U T R z → Relation.ReflTransGen (ChainStep v) (plain U T 0 0) z) := by
  obtain ⟨R,v,p,h,a,b,c⟩ := chain hb edge hu ht hn H d
  have q := h.reachable p a nz
  exact ⟨R,v,p,h.circuit c H,a,b,fun z => ⟨c z,fun e => (q z e).1⟩,fun z e => (q z e).2⟩

#print axioms exact_chain
#print axioms chain
end GammaQ
