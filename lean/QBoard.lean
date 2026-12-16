import QSlot
/- Symbolic description of the occupied cells in the prefix-zero slice. -/
noncomputable section
namespace GammaQ
variable {B u r d n : ℕ} [NeZero B] {U : Q B u} {T : Q B r} {l k : Fin n}

abbrev outer (z : Layer B u r d n) (i : Fin n) := (z.2.2 i).1
abbrev gamma (z : Layer B u r d n) (i : Fin n) := (z.2.2 i).2.2.1.2.2
abbrev ends (z : Layer B u r d n) (i : Fin n) := (z.2.2 i).2.2.2
abbrev flags (z : Layer B u r d n) (i : Fin n) := (z.2.2 i).2.2.1.1
def plain (U : Q B u) (T : Q B r) (c : Fin B) (j : ℕ) : Layer B u r d n :=
  (c,0,pattern U T j)
def bar (U : Q B u) (T : Q B r) (l k : Fin n) (a b : Q B u) (g h : Fin B) :
    Layer B u r d n := (sw B k.val,0,fun j =>
  if j = l then (a,T,(0,0,g),1) else
  if j = k then (b,T,(0,0,h),0) else pattern U T k.val j)

def Stage (U a b : Q B u) (g h : Fin B) :=
  (a = 0 ∧ b = U ∧ g = 1 ∧ h = 0) ∨
  (a = 0 ∧ b = 0 ∧ ((g = 1 ∧ h = 0) ∨ (g = 1 ∧ h = 1) ∨ (g = 0 ∧ h = 1))) ∨
  (a = U ∧ b = 0 ∧ g = 0 ∧ h = 1)
def polarity (a b : Q B u) (g h : Fin B) : ℚ :=
  if a = 0 ∧ b = 0 ∧ (g = 0 ∨ h = 0) then 1 else -1

abbrev Graph (B u r d n : ℕ) := ∀ l : Fin n, SiteRel B u r d l
def LocalCell (R : Graph B u r d n) (z : Layer B u r d n) :=
  ∃ l x p c i, Good x ∧ Used (R l) x p c i ∧ z = loc x p c i
def Guard (U : Q B u) (T : Q B r) (z : Layer B u r d n) :=
  ∃ l k : Fin n, k.val = l.val+1 ∧ ∃ a b g h, Stage U a b g h ∧ z = bar U T l k a b g h
def Tail (U : Q B u) (T : Q B r) (z : Layer B u r d n) :=
  (∃ j, j ≤ n ∧ z = plain U T 0 j) ∨ z = plain U T (sw B n) n
def Occupied (U : Q B u) (T : Q B r) (R : Graph B u r d n) (z : Layer B u r d n) :=
  LocalCell R z ∨ Guard U T z ∨ Tail U T z

variable {R : Graph B u r d n} {z : Layer B u r d n}

lemma locP (x : Site B u r d l) (p c i) :
    outer (loc x p c i) l = 0 ∧ gamma (loc x p c i) l = 0 ∧ flags (loc x p c i) l = p := by
  simp [outer,gamma,flags,loc,pos,mark]
lemma locOnly {x : Site B u r d l} (hx : Good x) (p c i) (j) (hj : outer (loc x p c i) j = 0) :
    j = l := by
  by_contra e
  simp only [outer,loc,pos,fill_ne _ _ e] at hj
  exact hx.2 ⟨j,e⟩ hj

lemma Guard.protected (h : Guard U T z) : ∃ j, outer z j = 0 ∧ gamma z j = 1 := by
  obtain ⟨l,k,nx,a,b,g,h,s,rfl⟩ := h
  have ne : k ≠ l := by omega
  have H : a = 0 ∧ g = 1 ∨ b = 0 ∧ h = 1 := by unfold Stage at s; tauto
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨l,by simp [bar,outer,gamma]⟩
  exact ⟨k,by simp [bar,outer,gamma,ne]⟩

lemma Guard.simple (h : Guard U T z) (j) :
    (outer z j = 0 ∨ outer z j = U) ∧ Binary (gamma z j) ∧ flags z j = 0 := by
  obtain ⟨l,k,_,a,b,g,h,s,rfl⟩ := h
  have P : (a = 0 ∨ a = U) ∧ (b = 0 ∨ b = U) ∧ Binary g ∧ Binary h := by
    unfold Stage at s; unfold Binary; tauto
  by_cases e : j = l
  · simp [bar,e,outer,gamma,flags,P.1,P.2.2.1]
  by_cases f : j = k
  · subst j; simp only [bar,outer,gamma,flags,e,ite_false,ite_true]
    exact ⟨P.2.1,P.2.2.2,True.intro⟩
  simp [bar,e,f,outer,gamma,flags,pattern,ordinary,Binary]

lemma Tail.simple (h : Tail U T z) (j) :
    outer z j = U ∧ Binary (ends z j) ∧ Binary z.1 := by
  have swB : Binary (sw B n) := by unfold sw Binary; split <;> simp
  rcases h with ⟨t,_,rfl⟩|rfl
  · exact ⟨rfl,by simp only [ends,plain,pattern,ordinary,Binary]; split <;> simp,.inl rfl⟩
  exact ⟨rfl,by simp [ends,plain,pattern,ordinary,Binary],swB⟩

lemma Occupied.noP (e : Occupied U T R z) (hz : ∀ i, outer z i ≠ 0) : Tail U T z := by
  rcases e with ⟨l,x,p,c,i,_,_,rfl⟩|g|t
  · exact (hz l (locP x p c i).1).elim
  · obtain ⟨j,h,_⟩ := g.protected
    exact (hz j h).elim
  exact t

lemma Occupied.active (hb : 2 ≤ B) (hu : U ≠ 0) {x : Site B u r d l} {p c i}
    (e : Occupied U T R (loc x p c i)) (hx : Good x ∨ p ≠ 0) :
    Good x ∧ Used (R l) x p c i := by
  rcases e with ⟨k,y,q,z,b,hy,w,eq⟩|g|t
  · obtain rfl := sameSlot hy eq
    obtain ⟨rfl,hh,rfl⟩ := sameSite eq
    obtain ⟨rfl,rfl,_⟩ := Prod.mk.inj hh |>.imp_right Prod.mk.inj
    exact ⟨hy,w⟩
  · rcases hx with hx|ne
    · obtain ⟨j,hj,hg⟩ := g.protected
      obtain rfl := locOnly hx p c i j hj
      exact (digits_ne hb ((locP x p c i).2.1.symm.trans hg)).elim
    exact (ne ((locP x p c i).2.2.symm.trans (g.simple l).2.2)).elim
  exact (hu ((t.simple l).1.symm.trans (locP x p c i).1)).elim

lemma Occupied.guardLine (hu : U ≠ 0) (e : Occupied U T R z) (i) (hi : outer z i = 0) :
    Binary (gamma z i) := by
  rcases e with ⟨l,x,p,c,b,hx,_,rfl⟩|g|t
  · obtain rfl := locOnly hx p c b i hi
    exact .inl (locP x p c b).2.1
  · exact (g.simple i).2.1
  exact (hu ((t.simple i).1.symm.trans hi)).elim

lemma Occupied.outerLine (hb : 2 ≤ B) (e : Occupied U T R z) (i)
    (hi : (∀ j, j ≠ i → outer z j ≠ 0) ∨ ∃ j, outer z j = 0 ∧ gamma z j = 1) :
    outer z i = 0 ∨ outer z i = U := by
  rcases e with ⟨l,x,p,c,b,hx,_,rfl⟩|g|t
  · rcases hi with h|⟨j,hj,hg⟩
    · by_cases eq : l = i
      · subst i; exact .inl (locP x p c b).1
      exact (h l eq (locP x p c b).1).elim
    obtain rfl := locOnly hx p c b j hj
    exact (digits_ne hb ((locP x p c b).2.1.symm.trans hg)).elim
  · exact (g.simple i).1
  exact .inr (t.simple i).1

lemma bar_height (U : Q B u) (T : Q B r) (nx : k.val = l.val+1) (a b g h) (i) :
    ends (bar U T l k a b g h : Layer B u r d n) i = if i.val < k.val then 1 else 0 := by
  by_cases e : i = l
  · simp [e,ends,bar,nx]
  by_cases f : i = k
  · subst i; simp [bar,e,ends]
  simp [bar,e,f,pattern,ordinary,ends]

lemma height_inj (hb : 2 ≤ B) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : ∀ t : Fin n, (if t.val < i then (1:Fin B) else 0) = (if t.val < j then 1 else 0)) :
    i = j := by
  rcases lt_trichotomy i j with l|l|l
  · have := h ⟨i,by omega⟩; simp [l,digits_ne hb] at this
  · exact l
  have := h ⟨j,by omega⟩; simp [l,(digits_ne hb).symm] at this

end GammaQ
