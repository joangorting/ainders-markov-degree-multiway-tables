import GammaDensePaint

/-! Propagation through the slots, both switches, and the final ordinary tail. -/
noncomputable section
namespace Gamma.Dense

variable {u r d n : ℕ} {U : Q u} {T : Q r}
lemma chain {U' T'} (edge : Edge 0 U) (hu : Trail {x | x ≠ 0} U U' (2^u-1))
    (ht : Trail {x | x ≠ 0} T T' (2^r-1)) (hn : 0 < n) (H d : ℕ) :
    ∃ v : Layer u r d n → ℚ, Ports v H ∧ Circuit v (plain U T 0 0) H ∧
      v (plain U T 0 0) = 1 ∧ v (plain U T 0 1) = level u r d n H n ∧
      ∀ z, v z ≠ 0 → touched U T z := by
  choose A spec using fun l : Fin n => slot hu ht l H d
  obtain ⟨v,hv,br,start,tail,tip,cover⟩ := layout hu.ends.1 hn T A H
  have P (l) := spec l v (hv l)
  have f (l) := (P l).2.1
  have g (l) := (P l).2.2.1
  refine ⟨v,fun l => (P l).1,?_,start,tail 1 (by decide) hn,cover⟩
  intro w hw pw wa
  have step {a b} (e : Edge a b) (eq : v a = v b) (z : w a = 0) : w b = 0 :=
    (e v w hw eq).symm.trans z
  have run (l : Fin n) := (P l).2.2.2 w hw pw
  have finish (l : Fin n) (z : w (first U T l) = 0) : w (last U T l) = 0 :=
    run l z _ (slotPath U T hu ht l).ends.2.1 _ (.inl rfl) 1
  have cross (l k : Fin n) (next : k.val = l.val+1) (z : w (last U T l) = 0) :
      w (bridge U T l k) = 0 :=
    step (leftLink edge next) (by rw [g,br l k next,next]) z
  have begin0 (j : ℕ) (hj : j < n) : w (first U T ⟨j,hj⟩) = 0 := by
    induction j with
    | zero =>
      exact step (startLink edge rfl) (by rw [start,f]; simp [level]) wa
    | succ j ih =>
      let l : Fin n := ⟨j,by omega⟩
      let k : Fin n := ⟨j+1,hj⟩
      exact step (rightLink (l := l) (k := k) edge rfl) (by rw [br l k rfl,f])
        (cross l k rfl (finish l (ih _)))
  have F (l : Fin n) : w (first U T l) = 0 := begin0 _ l.isLt
  have G (l : Fin n) := finish l (F l)
  have tip0 : w (plain U T (sw n) n) = 0 := by
    let l : Fin n := ⟨n-1,by omega⟩
    have e : l.val+1 = n := by unfold l; simp; omega
    exact step (endLink edge e) (by rw [g,tip,e]) (G l)
  have tn : w (plain U T 0 n) = 0 :=
    step ((bitEdge (sw n) 0).left _) (by erw [tip,tail n hn le_rfl]) tip0
  have tj (j : ℕ) (hj : j ≤ n) : w (plain U T 0 j) = 0 := by
    by_cases h : j = 0
    · exact h.symm ▸ wa
    refine Nat.decreasingInduction' (P := fun i => w (plain U T 0 i) = 0) ?_ hj tn
    intro i hi ji
    exact step (tailLink U T i hi) (by rw [tail _ (by omega) hi,tail i (by omega) hi.le])
  funext z
  by_cases e : v z = 0
  · exact hw.zero z e
  rcases cover _ e with ⟨l,x,h,b,hx,hh,rfl⟩|⟨l,k,next,rfl⟩|⟨j,hj,rfl⟩|rfl
  · exact run _ (F l) x hx h hh b
  · exact cross _ _ next (G l)
  · exact tj j hj
  exact tip0
end Gamma.Dense
