import QMain
/- Auditor's restatement, written without using the repo's definitions of line, fiber,
   connects, basis, admits or minDegCap. Tables are ℕ-valued, so feasibility is built in. -/
open Finset Asymptotics Filter

namespace Blind
abbrev Idx (q n : ℕ) := Fin n → Fin q

/-- Sum along the line in direction i through the other coordinates y. -/
def lineSum {q n : ℕ} {R : Type} [AddCommMonoid R] (T : Idx q (n+1) → R)
    (i : Fin (n+1)) (y : Idx q n) : R :=
  ∑ t : Fin q, T (i.insertNth (α := fun _ => Fin q) t y)

def IsMove {q n : ℕ} (z : Idx q (n+1) → ℤ) : Prop := z ≠ 0 ∧ ∀ i y, lineSum z i y = 0
def posMass {q n : ℕ} (z : Idx q (n+1) → ℤ) : ℕ := ∑ x, (z x).toNat

/-- Any two nonnegative tables with equal line sums are joined by a finite walk of
    nonnegative tables whose increments are plus or minus elements of M. -/
def Connects {q n : ℕ} (M : Set (Idx q (n+1) → ℤ)) : Prop :=
  ∀ u v : Idx q (n+1) → ℕ, (∀ i y, lineSum u i y = lineSum v i y) →
    ∃ (L : ℕ) (w : ℕ → Idx q (n+1) → ℕ), w 0 = u ∧ w L = v ∧ ∀ j < L, ∃ z ∈ M,
      (∀ x, (w (j+1) x : ℤ) = w j x + z x) ∨ (∀ x, (w (j+1) x : ℤ) = w j x - z x)

def Caps (q n : ℕ) : Set ℕ := {B | ∃ M : Set (Idx q (n+1) → ℤ), M.Finite ∧
  (∀ z ∈ M, IsMove z ∧ posMass z ≤ B) ∧ Connects M}

/-- Markov degree of the (n+1)-axis table with q levels per axis. -/
noncomputable def D (q n : ℕ) : ℕ := sInf (Caps q n)

variable {q n : ℕ}

lemma ker_iff [NeZero q] (z : Idx q (n+1) → ℤ) :
    (∀ i y, lineSum z i y = 0) ↔ GammaQ.kerZ z := by
  have h := GammaQ.equal_iff (q := q) (n := n) 0 z
  have e : GammaQ.margin (0 : GammaQ.Table q (n+1)) = 0 := by ext; simp [GammaQ.margin]
  rw [e] at h
  constructor
  · intro H i x
    rw [h.mp (funext fun i => funext fun y => H i y) i x]; simp [GammaQ.line]
  · intro H i y
    exact congrFun (congrFun (h.mpr fun i x => by rw [H i x]; simp [GammaQ.line]) i) y

lemma caps_iff [NeZero q] (B : ℕ) : B ∈ Caps q n ↔ GammaQ.admits q (n+1) B := by
  classical
  constructor
  · rintro ⟨M,fin,mv,conn⟩
    refine ⟨fin.toFinset,⟨fun z hz => ?_,?_⟩,fun z hz => (mv z (fin.mem_toFinset.mp hz)).2⟩
    · have h := mv z (fin.mem_toFinset.mp hz)
      exact ⟨h.1.1,(ker_iff z).mp h.1.2⟩
    intro p v hp hv
    have eq : ∀ i y, lineSum (fun x => (p x).toNat) i y = lineSum (fun x => (v x).toNat) i y := by
      intro i y
      have h := congrFun (congrFun ((GammaQ.equal_iff p v).mpr hv.2) i) y
      apply Nat.cast_injective (R := ℤ)
      unfold lineSum
      push_cast
      simpa [GammaQ.margin,max_eq_left (hp.1 _),max_eq_left (hv.1 _)] using h.symm
    obtain ⟨L,w,w0,wL,st⟩ := conn _ _ eq
    have W0 : (fun x => (w 0 x : ℤ)) = p := by
      funext x; rw [w0]; exact Int.toNat_of_nonneg (hp.1 x)
    have WL : (fun x => (w L x : ℤ)) = v := by
      funext x; rw [wL]; exact Int.toNat_of_nonneg (hv.1 x)
    have walk (j) (hj : j ≤ L) : GammaQ.fiber p (fun x => (w j x : ℤ)) ∧
        Relation.ReflTransGen (fun x y => GammaQ.fiber p x ∧ GammaQ.fiber p y ∧
        (y - x ∈ (fin.toFinset : Set _) ∨ x - y ∈ (fin.toFinset : Set _))) p
          (fun x => (w j x : ℤ)) := by
      induction j with
      | zero => rw [W0]; exact ⟨hp,.refl⟩
      | succ j ih =>
        obtain ⟨f,r⟩ := ih (by omega)
        obtain ⟨z,hz,h⟩ := st j hj
        have kz := (ker_iff z).mp (mv z hz).1.2
        have fs : GammaQ.fiber p (fun x => (w (j+1) x : ℤ)) := by
          refine ⟨fun x => Int.natCast_nonneg _,fun i x => ?_⟩
          rw [← f.2 i x]
          have k := kz i x
          unfold GammaQ.line at k ⊢
          rcases h with h|h
          · simp only [h,Finset.sum_add_distrib,k,add_zero]
          · simp only [h,Finset.sum_sub_distrib,k,sub_zero]
        refine ⟨fs,r.tail ⟨f,fs,?_⟩⟩
        rcases h with h|h
        · left
          have : (fun x => (w (j+1) x : ℤ)) - (fun x => (w j x : ℤ)) = z := by
            funext x; simp [h]
          rw [this]; simpa using hz
        · right
          have : (fun x => (w j x : ℤ)) - (fun x => (w (j+1) x : ℤ)) = z := by
            funext x; simp [h]
          rw [this]; simpa using hz
    exact WL ▸ (walk L le_rfl).2
  · rintro ⟨M,⟨mv,conn⟩,bd⟩
    refine ⟨M,M.finite_toSet,fun z hz => ⟨⟨(mv z hz).1,(ker_iff z).mpr (mv z hz).2⟩,bd z hz⟩,?_⟩
    intro u v eq
    let p : GammaQ.Table q (n+1) := fun x => (u x : ℤ)
    have fp : GammaQ.fiber p p := ⟨fun x => Int.natCast_nonneg _,fun _ _ => rfl⟩
    have fv : GammaQ.fiber p (fun x => (v x : ℤ)) := by
      refine ⟨fun x => Int.natCast_nonneg _,(GammaQ.equal_iff _ _).mp ?_⟩
      funext i y
      have h := congrArg (Nat.cast (R := ℤ)) (eq i y)
      simpa [lineSum,GammaQ.margin,p] using h.symm
    have key : ∀ y, Relation.ReflTransGen (fun x y => GammaQ.fiber p x ∧ GammaQ.fiber p y ∧
        (y - x ∈ (M : Set _) ∨ x - y ∈ (M : Set _))) p y →
        ∃ (L : ℕ) (w : ℕ → Idx q (n+1) → ℕ), w 0 = u ∧ (∀ x, (w L x : ℤ) = y x) ∧
          ∀ j < L, ∃ z ∈ (M : Set (Idx q (n+1) → ℤ)), (∀ x, (w (j+1) x : ℤ) = w j x + z x) ∨
            (∀ x, (w (j+1) x : ℤ) = w j x - z x) := by
      intro y r
      induction r with
      | refl => exact ⟨0,fun _ => u,rfl,fun _ => rfl,by simp⟩
      | @tail a c _ e ih =>
        obtain ⟨L,w,w0,wL,st⟩ := ih
        refine ⟨L+1,fun j => if j ≤ L then w j else fun x => (c x).toNat,by simp [w0],?_,?_⟩
        · intro x; simpa using e.2.1.1 x
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|h
        · simpa [show j ≤ L by omega,show j+1 ≤ L by omega] using st j h
        subst j
        have C (x) : ((c x).toNat : ℤ) = c x := Int.toNat_of_nonneg (e.2.1.1 x)
        rcases e.2.2 with h|h
        · exact ⟨_,h,.inl fun x => by simp only [le_refl,ite_true,show ¬ L+1 ≤ L by omega,ite_false,C,wL,Pi.sub_apply]; ring⟩
        · exact ⟨_,h,.inr fun x => by simp only [le_refl,ite_true,show ¬ L+1 ≤ L by omega,ite_false,C,wL,Pi.sub_apply]; ring⟩
    obtain ⟨L,w,w0,wL,st⟩ := key _ (conn p _ fp fv)
    exact ⟨L,w,w0,funext fun x => Nat.cast_injective (R := ℤ) (wL x),st⟩

/-- The repo's quantity is the independently stated Markov degree. -/
theorem D_eq [NeZero q] : D q n = GammaQ.minDegCap q (n+1) := by
  apply le_antisymm
  · exact Nat.sInf_le ((caps_iff _).mpr ((GammaQ.reference ..).mp le_rfl))
  · have ne : (Caps q n).Nonempty := ⟨_,(caps_iff _).mpr ((GammaQ.reference ..).mp le_rfl)⟩
    exact (GammaQ.reference ..).mpr ((caps_iff _).mp (Nat.sInf_mem ne))

/-- The headline for the independent definition; n+1 is the number of axes. -/
theorem theta (q : ℕ) (hq : 3 ≤ q) :
    (fun n : ℕ => Real.logb 2 (D q n)) =Θ[atTop]
      (fun n : ℕ => ((n:ℝ)+1) * ((q:ℝ)-1)^(n+1)) := by
  have : NeZero q := ⟨by omega⟩
  have h0 := GammaQ.minDegCap_q_theta q hq
  have h := And.intro (h0.1.comp_tendsto (tendsto_add_atTop_nat 1)) (h0.2.comp_tendsto (tendsto_add_atTop_nat 1))
  have e : ((q-1 : ℕ) : ℝ) = (q:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have f : (fun n : ℕ => Real.logb 2 (D q n)) =
      (fun m => Real.logb 2 (GammaQ.minDegCap q m)) ∘ (fun n => n+1) := by
    funext n; simp [D_eq]
  have g : (fun n : ℕ => ((n:ℝ)+1) * ((q:ℝ)-1)^(n+1)) =
      (fun m : ℕ => (m:ℝ) * ((q-1 : ℕ) : ℝ)^m) ∘ (fun n => n+1) := by
    funext n; simp [e]
  rw [f,g]
  exact h

/-- Calibration: two levels must give the classical value 2^(m-1). -/
theorem binary (n : ℕ) (hn : 0 < n) : GammaQ.minDegCap 2 (n+1) = 2^n := by
  classical
  have one (m : ℕ) (x : GammaQ.X 1 m) (c : GammaQ.Cell 1 m) : |GammaQ.Bmat m x c| = 1 := by
    unfold GammaQ.Bmat
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    generalize x i = t
    generalize c i = a
    fin_cases t <;> fin_cases a <;> simp [GammaQ.factor]
  apply le_antisymm
  · have h := GammaQ.degree_bound 1 (n+1) (by omega)
    have d := GammaQ.hadamard_sq 1 (n+1)
    have d1 : GammaQ.Delta 1 (n+1) ≤ 1 := by
      simp only [one_pow] at d
      nlinarith
    refine h.trans ((Nat.div_le_div_right (Nat.mul_le_mul_left _ d1)).trans ?_)
    simp [pow_succ]
  · let a : GammaQ.Table 2 n := fun x => GammaQ.Bmat (b := 1) n x 0
    have ka : GammaQ.kerZ a := fun i x => GammaQ.Bmat_line_zero i x 0
    have pa : GammaQ.primitiveCircuit a := by
      refine ⟨ka,fun h => ?_,fun z hz _ => ⟨z (GammaQ.binToX (b := 1) 0),fun x => ?_⟩⟩
      · have := one n 0 0
        rw [show GammaQ.Bmat n 0 0 = 0 from congrFun h 0] at this
        simp at this
      · have h := GammaQ.kerR_eq_Bmat (b := 1) hz x
        rw [Fintype.sum_unique] at h
        rw [h,mul_comm]
        congr 1
    have h := GammaQ.forced_degree (B := 2) (by decide) a hn pa
    have m : GammaQ.norm1 a = 2^n := by
      unfold GammaQ.norm1
      simp [a,one]
    rw [m] at h
    exact_mod_cast h

/-- Calibration: 3x3x3 tables need a move of degree 6, as in the literature. -/
theorem ternary_cube : 6 ≤ GammaQ.minDegCap 3 3 := by
  let a : GammaQ.Table 3 2 := fun x => ![![1,-1,0],![0,1,-1],![-1,0,1]] (x 0) (x 1)
  have L0 (z : GammaQ.Table 3 2) (x) : GammaQ.line z 0 x = z ![0,x 1] + z ![1,x 1] + z ![2,x 1] := by
    have h (t : Fin 3) : Function.update x 0 t = ![t,x 1] := by
      funext i; fin_cases i <;> simp
    simp only [GammaQ.line,h,Fin.sum_univ_three]
  have L1 (z : GammaQ.Table 3 2) (x) : GammaQ.line z 1 x = z ![x 0,0] + z ![x 0,1] + z ![x 0,2] := by
    have h (t : Fin 3) : Function.update x 1 t = ![x 0,t] := by
      funext i; fin_cases i <;> simp
    simp only [GammaQ.line,h,Fin.sum_univ_three]
  have k : GammaQ.kerZ a := by unfold GammaQ.kerZ GammaQ.kerR; decide +kernel
  have pa : GammaQ.primitiveCircuit a := by
    refine ⟨k,fun h => by simpa [a] using congrFun h ![0,0],fun z hz s => ⟨z ![0,0],?_⟩⟩
    have c0 (t : Fin 3) := (L0 z ![0,t]).symm.trans (hz 0 _)
    have c1 (t : Fin 3) := (L1 z ![t,0]).symm.trans (hz 1 _)
    have s0 : z ![0,2] = 0 := s _ (by simp [a])
    have s1 : z ![1,0] = 0 := s _ (by simp [a])
    have s2 : z ![2,1] = 0 := s _ (by simp [a])
    have u0 := c0 0
    have u1 := c0 1
    have u2 := c0 2
    have v0 := c1 0
    have v1 := c1 1
    have v2 := c1 2
    simp at u0 u1 u2 v0 v1 v2
    intro x
    have e : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
    rw [e]
    generalize x 0 = i
    generalize x 1 = j
    fin_cases i <;> fin_cases j <;> simp [a] <;> omega
  have h := GammaQ.forced_degree (B := 3) (by decide) a (by decide) pa
  have m : GammaQ.norm1 a = 6 := by decide +kernel
  rw [m] at h
  exact_mod_cast h

#print axioms D_eq
#print axioms theta
#print axioms binary
#print axioms ternary_cube
end Blind
