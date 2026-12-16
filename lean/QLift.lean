import QSpec
/- Primitive extraction and the two-table fiber, adapted from GammaCore and
   FiberCert Proof75 (MIT, see FIBERCERT_LICENSE). -/
namespace GammaQ
open Finset
variable {B n : ℕ}

def primitiveCircuit (a : Table B n) := kerZ a ∧ a ≠ 0 ∧
  ∀ z, kerZ z → (∀ x, a x = 0 → z x = 0) → ∃ t : ℤ, ∀ x, z x = t * a x

lemma extract (a : Table B n) (u : Cell B n) (ha : kerZ a) (hu : a u ≠ 0) :
    ∃ c : Table B n, primitiveCircuit c ∧ c u ≠ 0 ∧ ∀ x, a x = 0 → c x = 0 := by
  classical
  let P (c : Table B n) := kerZ c ∧ 0 < c u ∧ ∀ x, a x = 0 → c x = 0
  let S (c : Table B n) := univ.filter fun x => c x ≠ 0
  have hex : ∃ k, ∃ c, P c ∧ (S c).card = k := by
    rcases lt_or_gt_of_ne hu with h|h
    · refine ⟨_, -a, ⟨?_, by simpa using h, fun x e => by simp [e]⟩, rfl⟩
      intro i x
      have hh := ha i x
      simp only [line, Pi.neg_apply] at hh ⊢
      rw [sum_neg_distrib,hh,neg_zero]
    · exact ⟨_,a,⟨ha,h,fun _ e => e⟩,rfl⟩
  have he : ∃ m : ℕ, ∃ c, P c ∧ (S c).card = Nat.find hex ∧ c u = (m:ℤ) := by
    obtain ⟨c,hc,e⟩ := Nat.find_spec hex
    exact ⟨(c u).toNat,c,hc,e,(Int.toNat_of_nonneg hc.2.1.le).symm⟩
  obtain ⟨c,⟨hc,cp,h0⟩,hS,cm⟩ := Nat.find_spec he
  refine ⟨c,⟨hc,fun e => cp.ne' (congrFun e u),?_⟩,cp.ne',h0⟩
  intro z hz hsub
  have minimal (w : Table B n) (hw : kerZ w) (hp : 0 < w u) (hs : ∀ x, c x = 0 → w x = 0) :
      c u ≤ w u ∧ ∀ x, w x = 0 → c x = 0 := by
    have pw : P w := ⟨hw,hp,fun x h => hs x (h0 x h)⟩
    have sw : S w ⊆ S c := by
      intro x hx
      simp only [S,mem_filter,mem_univ,true_and] at hx ⊢
      exact mt (hs x) hx
    have eq := eq_of_subset_of_card_le sw (hS.le.trans (Nat.find_min' hex ⟨w,pw,rfl⟩))
    have L := Nat.find_min' he (m := (w u).toNat) ⟨w,pw,by rw [eq,hS],(Int.toNat_of_nonneg hp.le).symm⟩
    refine ⟨by omega, fun x h => ?_⟩
    by_contra e
    have mem : x ∈ S c := by simp [S,e]
    rw [← eq] at mem
    simp [S,h] at mem
  let t := z u / c u
  let d : Table B n := fun x => z x - t * c x
  have hd : kerZ d := by
    intro i x
    have H := hz i x
    have G := hc i x
    unfold line at H G ⊢
    unfold d
    simp only [sum_sub_distrib,← mul_sum,H,G,mul_zero,sub_zero]
  have ds (x) (h : c x = 0) : d x = 0 := by simp [d,h,hsub x h]
  have du : d u = 0 := by
    have e : d u = z u % c u := by
      unfold d t
      rw [mul_comm]
      have := Int.emod_add_mul_ediv (z u) (c u)
      omega
    have := Int.emod_nonneg (z u) cp.ne'
    have lt := Int.emod_lt_of_pos (z u) cp
    by_contra hn
    have := (minimal _ hd (by omega) ds).1
    omega
  refine ⟨t, fun x => sub_eq_zero.mp (show d x = 0 from ?_)⟩
  by_contra ne
  let w : Table B n := fun i => d x * d x * c i - c x * d x * d i
  have kw : kerZ w := by
    intro i y
    have H := hd i y
    have G := hc i y
    unfold line at H G ⊢
    unfold w
    simp only [sum_sub_distrib,← mul_sum,H,G,mul_zero,sub_zero]
  have wp : 0 < w u := by
    simp only [w,du,mul_zero,sub_zero]
    exact mul_pos (mul_self_pos.mpr ne) cp
  exact ne (ds x ((minimal _ kw wp (fun i hi => by simp [w,hi,ds i hi])).2 x (by unfold w; ring)))

lemma edge {p q : Table B n} (hne : p ≠ q) (two : ∀ t, fiber p t ↔ t = p ∨ t = q)
    (M : Set (Table B n)) (hm : connects M) : q - p ∈ M ∨ p - q ∈ M := by
  by_contra bad
  have H (t : Table B n) (ht : Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧
      (y - x ∈ M ∨ x - y ∈ M)) p t) : t = p := by
    induction ht with
    | refl => rfl
    | @tail x y _ e ih =>
      rcases (two y).mp e.2.1 with h|h
      · exact h
      · exact (bad (by rw [← h, ← ih]; exact e.2.2)).elim
  exact hne (H q (hm p q ((two p).mpr (.inl rfl)) ((two q).mpr (.inr rfl)))).symm

abbrev row (z : Table B (n+1)) (t : Fin B) : Table B n := fun x => z (Fin.cons t x)
lemma split [NeZero B] (z : Table B (n+1)) : kerZ z ↔
    (∀ x, ∑ i, row z i x = 0) ∧ (∀ t, kerZ (row z t)) := by
  have E (t : Fin B) (x : Cell B n) :
      line z 0 (Fin.cons t x) = ∑ i, row z i x := by simp only [line, Fin.update_cons_zero,row]
  have F (i : Fin n) (t : Fin B) (x : Cell B n) :
      line z i.succ (Fin.cons t x) = line (row z t) i x := by simp only [line,row,Fin.cons_update]
  constructor
  · intro h
    exact ⟨fun x => (E 0 x).symm.trans (h _ _),fun t i x => (F i t x).symm.trans (h _ _)⟩
  · rintro ⟨h,g⟩ i x
    obtain ⟨⟨t,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).surjective x
    cases i using Fin.cases with
    | zero => exact (E t y).trans (h y)
    | succ i => exact (F i t y).trans (g t i y)

lemma dk {p q : Table B n} (h : fiber p q) : kerZ (q - p) := by
  intro i x
  simp only [line,Pi.sub_apply,sum_sub_distrib]
  exact sub_eq_zero.mpr (h.2 i x)

variable [NeZero B]
def paired (a c : Table B n) : Table B (n+1) :=
  fun x => if x 0 = 0 then a (Fin.tail x) else if x 0 = 1 then c (Fin.tail x) else 0
@[simp] lemma pr (a c : Table B n) (t : Fin B) (x : Cell B n) :
    row (paired a c) t x = if t = 0 then a x else if t = 1 then c x else 0 := by
  simp [row,paired]

lemma sum2 (h : (0 : Fin B) ≠ 1) (f : Fin B → ℤ)
    (off : ∀ i, i ≠ 0 → i ≠ 1 → f i = 0) : ∑ i, f i = f 0 + f 1 := by
  rw [← sum_subset (subset_univ ({0,1} : Finset (Fin B))) (by
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    exact off i hi.1 hi.2),sum_pair h]

theorem primitiveLift (h01 : (0 : Fin B) ≠ 1) (a : Table B n) (hn : 0 < n)
    (ha : primitiveCircuit a) :
    ∃ p q : Table B (n+1), p ≠ q ∧ (∀ t, fiber p t ↔ t = p ∨ t = q) ∧
      norm1 (q-p) = 2 * norm1 a := by
  let l : Table B n := fun x => max (-a x) 0
  let r : Table B n := fun x => max (a x) 0
  let p := paired l r
  let q := paired r l
  have D (x : Cell B n) : r x - l x = a x := by unfold r l; omega
  have np : ∀ x, 0 ≤ p x := by intro x; unfold p paired l r; split_ifs <;> omega
  have nq : ∀ x, 0 ≤ q x := by intro x; unfold q paired l r; split_ifs <;> omega
  obtain ⟨u,hu⟩ : ∃ u, a u ≠ 0 := Function.ne_iff.mp ha.2.1
  have F (t) (x) : row (q-p) t x = if t = 0 then a x else if t = 1 then -a x else 0 := by
    change row q t x - row p t x = _
    simp only [p,q,pr]; split_ifs <;> specialize D x <;> omega
  have hne : p ≠ q := by
    intro h
    have H := F 0 u
    rw [h,sub_self] at H
    exact hu (by simpa [row,eq_comm] using H)
  have cq : fiber p q := by
    have K : kerZ (q-p) := by
      apply (split _).mpr
      constructor
      · intro x
        rw [sum2 h01 _ (by intro i hi hj; simp [F,hi,hj])]
        simp [F,h01.symm]
      intro t i x
      have hh := ha.1 i x
      unfold line at hh ⊢
      by_cases h : t = 0
      · simpa only [F,h,ite_true] using hh
      by_cases g : t = 1 <;> simp [F,h,g,sum_neg_distrib,hh]
    refine ⟨nq,fun i x => sub_eq_zero.mp ?_⟩
    simpa only [line,Pi.sub_apply,sum_sub_distrib] using K i x
  have two (t : Table B (n+1)) : fiber p t ↔ t = p ∨ t = q := by
    constructor
    · intro ft
      have g (i : Fin B) (x : Cell B n) : 0 ≤ row t i x := ft.1 _
      have z (j : Fin B) (hj : j ≠ 0) (hj' : j ≠ 1) (x : Cell B n) : row t j x = 0 := by
        let i : Fin n := ⟨0,hn⟩
        have h := ((split _).mp (dk ft)).2 j i x
        change ∑ b, (row t j (Function.update x i b) - row p j (Function.update x i b)) = 0 at h
        simp only [p,pr,hj,hj',ite_false,sub_zero] at h
        simpa using (sum_eq_zero_iff_of_nonneg (fun b _ => g j (Function.update x i b))).mp h
          (x i) (mem_univ _)
      have s (x : Cell B n) : row t 0 x + row t 1 x = l x + r x := by
        have h := ((split _).mp (dk ft)).1 x
        change ∑ i, (row t i x - row p i x) = 0 at h
        rw [sum_sub_distrib,sum2 h01 _ (fun j hj hj' => z j hj hj' x),
          sum2 h01 (fun i => row p i x) (by intro i hi hj; simp [p,hi,hj])] at h
        simpa [p,h01.symm] using sub_eq_zero.mp h
      obtain ⟨c,hc⟩ := ha.2.2 _ (((split _).mp (dk ft)).2 0) (by
        intro x hx
        have sx := s x
        have lx : l x = 0 := by simp [l,hx]
        have rx : r x = 0 := by simp [r,hx]
        change row t 0 x - row p 0 x = 0
        simp only [p,pr,ite_true]
        linarith [g 0 x,g 1 x])
      have eq (x) : row t 0 x - l x = c * a x := by
        have H := hc x
        change row t 0 x - row p 0 x = _ at H
        simpa [p] using H
      have choice : c = 0 ∨ c = 1 := by
        have hs := s u
        have he := eq u
        have g0 := g 0 u
        have g1 := g 1 u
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
      have ident (b : Table B (n+1)) (fb : fiber p b)
          (h : ∀ x, row t 0 x = row b 0 x) : t = b := by
        have diff : kerZ (t-b) := dk (p:=b) ⟨ft.1,fun i x => (ft.2 i x).trans (fb.2 i x).symm⟩
        have Z (i) (hi : i ≠ 0) (hj : i ≠ 1) (x) : row (t-b) i x = 0 := by
          have E := ((split _).mp (dk fb)).2 i ⟨0,hn⟩ x
          let j : Fin n := ⟨0,hn⟩
          change ∑ d, (row b i (Function.update x j d) - row p i (Function.update x j d)) = 0 at E
          simp only [p,pr,hi,hj,ite_false,sub_zero] at E
          have eb : row b i x = 0 := by
            simpa using (sum_eq_zero_iff_of_nonneg (fun d _ =>
              show 0 ≤ row b i (Function.update x j d) from fb.1 _)).mp E (x j) (mem_univ _)
          change row t i x - row b i x = 0
          rw [z i hi hj,eb,sub_zero]
        have L (x) : row (t-b) 0 x = 0 := sub_eq_zero.mpr (h x)
        have R (x) : row (t-b) 1 x = 0 := by
          have hh := ((split _).mp diff).1 x
          rwa [sum2 h01 _ (fun i h g => Z i h g x),L,zero_add] at hh
        apply sub_eq_zero.mp
        funext x
        obtain ⟨⟨i,y⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)).surjective x
        change row (t-b) i y = 0
        by_cases e : i = 0
        · subst i; exact L y
        by_cases f : i = 1
        · subst i; exact R y
        exact Z i e f y
      rcases choice with h|h
      · left; apply ident p ⟨np,fun _ _ => rfl⟩
        intro x
        simpa [p,h,sub_eq_zero] using eq x
      · right; apply ident q cq
        intro x
        simp only [q,pr,ite_true]
        have hx := eq x
        rw [h,one_mul] at hx
        linarith [D x]
    · rintro (rfl|rfl)
      · exact ⟨np,fun _ _ => rfl⟩
      · exact cq
  refine ⟨p,q,hne,two,?_⟩
  unfold norm1
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Fin B)) (fun x => |(q-p) x|),
    Fintype.sum_prod_type, sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  change ∑ i, |row (q-p) i x| = _
  rw [sum2 h01 _ (by intro i hi hj; simp [F,hi,hj])]
  simp [F,h01.symm,two_mul]

theorem forced_degree (h01 : (0 : Fin B) ≠ 1) (a : Table B n) (hn : 0 < n)
    (ha : primitiveCircuit a) : norm1 a ≤ (minDegCap B (n+1) : ℤ) := by
  obtain ⟨p,q,ne,two,hnorm⟩ := primitiveLift h01 a hn ha
  obtain ⟨M,⟨kerM,joins⟩,bd⟩ := (reference B (n+1) _).mp le_rfl
  have H (m) (hm : m ∈ M) : norm1 m ≤ 2 * (minDegCap B (n+1) : ℤ) := by
    rw [norm_degree _ (kerM _ hm).2]
    exact_mod_cast Nat.mul_le_mul_left 2 (bd m hm)
  rcases edge ne two _ joins with hmem|hmem
  · linarith [H _ hmem]
  · have e : norm1 (p-q) = norm1 (q-p) := by
      unfold norm1
      apply Finset.sum_congr rfl
      intro x _
      simp only [Pi.sub_apply,abs_sub_comm (p x)]
    linarith [H _ hmem]

#print axioms primitiveLift
#print axioms forced_degree
end GammaQ
