import GammaDenseLinks

/-! Extend consistent partial assignments by zero. Every collision check
is independent of the actual numerical gain. -/
noncomputable section
namespace Gamma.Dense

private def UniqueAt {X : Type} (R : X → ℚ → Prop) := ∀ z a b, R z a → R z b → a = b

private lemma union {X : Type} {R S : X → ℚ → Prop} (r : UniqueAt R) (s : UniqueAt S)
    (dis : ∀ z a b, R z a → S z b → False) : UniqueAt (fun z a => R z a ∨ S z a) := by
  rintro z a b (h|h) (g|g)
  · exact r _ _ _ h g
  · exact (dis _ _ _ h g).elim
  · exact (dis _ _ _ g h).elim
  exact s _ _ _ h g

private lemma paint {X : Type} {R : X → ℚ → Prop} (h : UniqueAt R) :
    ∃ v : X → ℚ, (∀ z a, R z a → v z = a) ∧ ∀ z, v z ≠ 0 → R z (v z) := by
  classical
  let v (z : X) := if e : ∃ a, R z a then e.choose else 0
  refine ⟨v,fun z a ha => ?_,fun z hz => ?_⟩
  · exact (dite_eq_left (show ∃ a, R z a from ⟨a,ha⟩)).trans
      (h _ _ _ (Exists.choose_spec ⟨a,ha⟩) ha)
  unfold v at *
  split <;> rename_i e
  · exact e.choose_spec
  exact (hz (dite_eq_right e)).elim

variable {u r d n H : ℕ} {U : Q u} {T : Q r}
def touched (U : Q u) (T : Q r) (z : Layer u r d n) :=
  (∃ l x h b, Good x ∧ Used h ∧ z = pos l x h b) ∨
  (∃ l k : Fin n, k.val = l.val+1 ∧ z = bridge U T l k) ∨
  (∃ j, j ≤ n ∧ z = plain U T 0 j) ∨ z = plain U T (sw n) n

lemma layout (hu : U ≠ 0) (hn : 0 < n) (T : Q r) (A : ∀ l : Fin n, Data u r d l) (H : ℕ) :
    ∃ v : Layer u r d n → ℚ, (∀ l, Agrees v (A l)) ∧
      (∀ l k : Fin n, k.val = l.val+1 → v (bridge U T l k) = level u r d n H k.val) ∧
      v (plain U T 0 0) = 1 ∧ (∀ j, 0 < j → j ≤ n → v (plain U T 0 j) = level u r d n H n) ∧
      v (plain U T (sw n) n) = level u r d n H n ∧ ∀ z, v z ≠ 0 → touched U T z := by
  let R (z : Layer u r d n) (a : ℚ) :=
    ∃ l x h b, Good x ∧ Used h ∧ z = pos l x h b ∧ a = A l x h b
  let S (z : Layer u r d n) (a : ℚ) :=
    ∃ l k : Fin n, k.val = l.val+1 ∧ z = bridge U T l k ∧ a = level u r d n H k.val
  let P (z : Layer u r d n) (a : ℚ) :=
    ∃ b j, ((b = 0 ∧ j ≤ n) ∨ (b = sw n ∧ j = n)) ∧ z = plain U T b j ∧
      a = if j = 0 then 1 else level u r d n H n
  have hr : UniqueAt R := by
    rintro z a b ⟨l,x,h,i,_,_,rfl,rfl⟩ ⟨k,y,q,j,hy,_,e,rfl⟩
    obtain rfl := sameSlot hy e
    obtain ⟨rfl,rfl,rfl⟩ := sameSite e
    rfl
  have hs : UniqueAt S := by
    rintro z a b ⟨l,k,hk,rfl,rfl⟩ ⟨i,j,hj,e,rfl⟩
    have := bridge_index hu e
    rw [show k.val = j.val by omega]
  have hp : UniqueAt P := by
    rintro z a b ⟨c,i,hi,rfl,rfl⟩ ⟨w,j,hj,e,rfl⟩
    split_ifs with h g
    · rfl
    · subst i
      have : c = 0 := by rcases hi with t|t; exact t.1; omega
      subst c
      exact (plain_ne hn _ _ (by omega) e).elim
    · subst j
      have : w = 0 := by rcases hj with t|t; exact t.1; omega
      subst w
      exact (plain_ne hn _ _ (by omega) e.symm).elim
    rfl
  have sp := union hs hp (by
    rintro _ _ _ ⟨l,k,_,rfl,_⟩ ⟨c,j,_,e,_⟩
    exact plain_bridge hu c j l k e.symm)
  obtain ⟨v,ev,cov⟩ := paint (union hr sp (by
    rintro _ _ _ ⟨l,x,h,b,hx,_,rfl,_⟩ (⟨i,j,hj,e,_⟩|⟨c,j,_,e,_⟩)
    · exact separate hx h b hj e
    exact plain_pos hu c j x h b e.symm))
  refine ⟨v,fun l x hx h hh b => ev _ _ (.inl ⟨l,x,h,b,hx,hh,rfl,rfl⟩),
    fun l k hk => ev _ _ (.inr (.inl ⟨l,k,hk,rfl,rfl⟩)),?_,?_,?_,?_⟩
  · exact ev _ _ (.inr (.inr ⟨0,0,.inl ⟨rfl,Nat.zero_le _⟩,rfl,rfl⟩))
  · intro j hj le
    exact ev _ _ (.inr (.inr ⟨0,j,.inl ⟨rfl,le⟩,rfl,by simp [hj.ne']⟩))
  · exact ev _ _ (.inr (.inr ⟨_,_,.inr ⟨rfl,rfl⟩,rfl,by simp [hn.ne']⟩))
  intro z nz
  unfold touched
  rcases cov _ nz with ⟨l,x,h,b,hx,hh,e,_⟩|⟨i,j,hj,e,_⟩|⟨c,j,g,e,_⟩
  · exact .inl ⟨l,x,h,b,hx,hh,e⟩
  · exact .inr (.inl ⟨i,j,hj,e⟩)
  rcases g with ⟨rfl,hj⟩|⟨rfl,rfl⟩
  · exact .inr (.inr (.inl ⟨j,hj,e⟩))
  exact .inr (.inr (.inr e))
end Gamma.Dense
