import SharpStatement

/-! Inverse entries of Boolean subcube matrices and circuit imbalance
of the real zero-line-sum space. The Boolean dimension is unchanged. -/
noncomputable section
namespace GammaCorollaries
open Fiber75 CircuitTransfer Matrix Filter Asymptotics
open scoped Classical

abbrev Vertex (k : ℕ) := Fin k → Bool
abbrev SquareMatrix (k : ℕ) (K : Type) := Matrix (Vertex k) (Vertex k) K

variable {k : ℕ} {K : Type} [Field K]

theorem vertex_count (k : ℕ) : Fintype.card (Vertex k) = 2^k := by
  simp [Vertex]

/-- Every coordinate is either free or fixed to the indicated bit. -/
def IsSubcubeRow (r : Vertex k → K) : Prop :=
  ∃ pat : Fin k → Option Bool, ∀ x, r x =
    if ∀ j b, pat j = some b → x j = b then 1 else 0

def IsSubcubeMatrix (M : SquareMatrix k K) : Prop := ∀ i, IsSubcubeRow (M i)

def bits (k : ℕ) : Bin k ≃ Vertex k := (Equiv.refl _).arrowCongr finTwoEquiv

def pattern : T ≃ Option Bool where
  toFun t := if t = 2 then none else some (decide (t = 1))
  invFun p := match p with
    | none => 2
    | some false => 0
    | some true => 1
  left_inv t := by fin_cases t <;> rfl
  right_inv p := by rcases p with _ | (_|_) <;> rfl

def faceRow (K : Type) [Field K] (x : X k) (a : Vertex k) : K :=
  if ∀ j b, pattern (x j) = some b → a j = b then 1 else 0

lemma subcube_iff (r : Vertex k → K) :
    IsSubcubeRow r ↔ ∃ x : X k, r = faceRow K x := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨fun i => pattern.symm (p i), funext fun a => by simp [faceRow,h]⟩
  rintro ⟨x,rfl⟩
  exact ⟨fun i => pattern (x i),fun _ => rfl⟩

lemma singleton_row (a : Vertex k) : IsSubcubeRow (Pi.single a (1 : K)) := by
  refine ⟨fun j => some (a j),fun x => ?_⟩
  simp [Pi.single_apply]
  simp only [← funext_iff]

lemma identity_subcube (k : ℕ) : IsSubcubeMatrix (1 : SquareMatrix k K) := by
  intro i
  convert singleton_row (K := K) i using 1
  funext j
  simp [Matrix.one_apply,Pi.single_apply,eq_comm]

def orientation (x : X k) : ℤ := ∏ j, if x j = 2 then (-1 : ℤ) else 1

lemma abs_orientation (x : X k) : |orientation x| = 1 := by
  rw [orientation, Finset.abs_prod]
  apply Finset.prod_eq_one
  intro j _
  split <;> norm_num

lemma signed_row (x : X k) (a : Bin k) :
    (Bmat k x a : K) = (orientation x : K) * faceRow K x (bits k a) := by
  have one (t : T) (u : Fin 2) : (binFactor t u : K) =
      (if t = 2 then (-1 : K) else 1) *
      (if ∀ b, pattern t = some b → finTwoEquiv u = b then 1 else 0) := by
    fin_cases t <;> fin_cases u <;> norm_num [pattern,binFactor,finTwoEquiv]
  simp only [Bmat, Int.cast_prod,one, Finset.prod_mul_distrib, Finset.prod_boole,
    Finset.mem_univ, true_implies, orientation, apply_ite Int.cast, Int.cast_neg,
    Int.cast_one, faceRow, bits, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_symm, Equiv.refl_apply]

/-- The extension is signed, with the original vector on binary cells. -/
def extend (v : Vertex k → K) (x : X k) : K :=
  ∑ b : Bin k, (Bmat k x b : K) * v (bits k b)

def cell (a : Vertex k) := binToX ((bits k).symm a)

lemma extend_cell (v : Vertex k → K) (a : Vertex k) : extend v (cell a) = v a := by
  simp [extend,cell,Bmat_bin]

lemma extend_restrict {z : X k → K} (h : kerR z) : extend (z ∘ cell) = z := by
  funext x
  simpa only [extend, Function.comp_apply, cell, Equiv.symm_apply_apply] using
    (kerR_eq_Bmat h x).symm

lemma extend_ker (v : Vertex k → K) : kerR (extend v) :=
  Bmat_lift_kerR (v ∘ bits k)

lemma extend_face (v : Vertex k → K) (x : X k) :
    extend v x = (orientation x : K) * (faceRow K x ⬝ᵥ v) := by
  unfold extend dotProduct
  rw [← Equiv.sum_comp (bits k) (fun a => faceRow K x a * v a),Finset.mul_sum]
  simp only [signed_row,mul_assoc]

lemma abs_extend [LinearOrder K] [IsStrictOrderedRing K] (v : Vertex k → K) (x : X k) :
    |extend v x| = |faceRow K x ⬝ᵥ v| := by
  rw [extend_face,abs_mul,← Int.cast_abs,abs_orientation,Int.cast_one,one_mul]

/-- Extract a square system from a finite separating family of allowed rows.
There is just one allowed row not annihilating the given vector. -/
theorem inverse_of_rigidity (v r : Vertex k → K) (hr : IsSubcubeRow r)
    (hn : r ⬝ᵥ v ≠ 0)
    (rigid : ∀ w : Vertex k → K,
      (∀ s, IsSubcubeRow s → s ⬝ᵥ v = 0 → s ⬝ᵥ w = 0) → r ⬝ᵥ w = 0 → w = 0) :
    ∃ (M : SquareMatrix k K) (b : Vertex k), IsSubcubeMatrix M ∧ M.det ≠ 0 ∧
      ∀ a, M⁻¹ a b = v a / (r ⬝ᵥ v) := by
  let S := {s : Vertex k → K | IsSubcubeRow s ∧ (s ⬝ᵥ v = 0 ∨ s = r)}
  obtain ⟨I,sub,span,li⟩ := exists_linearIndependent K S
  have fin : I.Finite := (Set.finite_range (faceRow K (k := k))).subset fun s hs => by
    obtain ⟨x,hx⟩ := (subcube_iff _).mp (sub hs).1
    exact ⟨x,hx.symm⟩
  let : Fintype I := fin.fintype
  let A : Matrix I (Vertex k) K := Matrix.of fun i => i.val
  have inj : Function.Injective A.mulVec := by
    intro w u eq
    have ann (s) (hs : s ∈ S) : s ⬝ᵥ (w-u) = 0 := by
      have mem : s ∈ Submodule.span K I := span.symm ▸ Submodule.subset_span hs
      refine Submodule.span_induction ?_ ?_ ?_ ?_ mem
      · intro t ht
        rw [dotProduct_sub,sub_eq_zero]
        exact congrFun eq ⟨t,ht⟩
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct,hx,hy,add_zero]
      · intro a x _ hx
        rw [smul_dotProduct,hx,smul_zero]
    exact sub_eq_zero.mp (rigid _ (fun s h e => ann s ⟨h,Or.inl e⟩) (ann r ⟨hr,Or.inr rfl⟩))
  have card : Fintype.card (Vertex k) = Fintype.card I := by
    apply le_antisymm
    · simpa only [Module.finrank_pi] using
        (Matrix.mulVec_injective_iff.mp inj).fintype_card_le_finrank
    simpa only [Module.finrank_pi] using li.fintype_card_le_finrank
  let e := Fintype.equivOfCardEq card
  let M : SquareMatrix k K := Matrix.of fun i => (e i).val
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp (li.comp e e.injective)
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have ex : ∃ b, M b ⬝ᵥ v ≠ 0 := by
    by_contra! h
    have z : M *ᵥ v = M *ᵥ 0 := by rw [mulVec_zero]; exact funext h
    exact hn (by rw [Matrix.mulVec_injective_of_isUnit hM z,dotProduct_zero])
  obtain ⟨b,hb⟩ := ex
  have rb : M b = r := ((sub (e b).property).2).resolve_left hb
  have eval : M *ᵥ v = (r ⬝ᵥ v) • Pi.single b 1 := by
    funext j
    change M j ⬝ᵥ v = _
    by_cases h : j = b
    · simp [h,rb]
    have z : M j ⬝ᵥ v = 0 := ((sub (e j).property).2).resolve_right
      (fun he => h (e.injective (Subtype.ext (he.trans rb.symm))))
    simp [z,h]
  refine ⟨M,b,fun i => (sub (e i).property).1,hd.ne_zero,fun a => ?_⟩
  have t := congrArg (M⁻¹ *ᵥ ·) eval
  rw [mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec,mulVec_smul,mulVec_single_one] at t
  rw [eq_div_iff hn,mul_comm]
  exact (congrFun t a).symm

section Bounds
variable [LinearOrder K] [IsStrictOrderedRing K]

/-- Row signs and a simultaneous change of index reduce the determinant
to the integral minor bounded by the weighted Hadamard inequality. -/
theorem subcube_determinant {M : SquareMatrix k K} (h : IsSubcubeMatrix M) :
    ∃ d : ℤ, |M.det| = (|d| : ℤ) ∧ |d| ≤ (SmithMarkov.cap k : ℤ) := by
  choose x hx using fun i => (subcube_iff _).mp (h i)
  let e := (Fintype.equivFin (Bin k)).symm
  let f := e.trans (bits k)
  let y := x ∘ f
  let A := Matrix.of fun i j => Bmat k (y i) (e j)
  let s := fun i => (orientation (y i) : K)
  have he : A.map (fun d => (d : K)) =
      Matrix.of fun i j => s i * (M.submatrix f f) i j := by
    ext i j
    simp only [A, map_apply,of_apply,submatrix_apply,hx,signed_row]
    rfl
  have hs : |∏ i, s i| = 1 := by
    rw [Finset.abs_prod]
    simp [s,← Int.cast_abs,abs_orientation]
  refine ⟨A.det,?_,SmithMarkov.minor_cap k e y⟩
  rw [Int.cast_abs, Int.cast_det, he, det_mul_column,det_submatrix_equiv_self,abs_mul,hs,one_mul]

theorem subcube_det_ge_one {M : SquareMatrix k K} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) : 1 ≤ |M.det| := by
  obtain ⟨d,e,_⟩ := subcube_determinant h
  have hn : d ≠ 0 := by
    intro he
    exact (abs_ne_zero.mpr hu) (by simp [e,he])
  rw [e]
  have hp := abs_pos.mpr hn
  exact_mod_cast (show (1 : ℤ) ≤ |d| by omega)

/-- Each cofactor replaces one row by a singleton subcube. -/
theorem subcube_inverse_upper {M : SquareMatrix k K} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) : |M⁻¹ a b| ≤ (SmithMarkov.cap k : K) := by
  have ht : IsSubcubeMatrix (M.updateRow b (Pi.single a 1)) := by
    intro i
    by_cases hi : i = b
    · rw [hi,updateRow_self]
      exact singleton_row a
    rw [updateRow_ne hi]
    exact h i
  obtain ⟨d,e,hd⟩ := subcube_determinant ht
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply,abs_mul,abs_inv, e, inv_mul_eq_div]
  exact (div_le_self (by positivity) (subcube_det_ge_one h hu)).trans (by exact_mod_cast hd)

end Bounds

/-- Scalar extension preserves the matrix, its nonsingularity and the inverse. -/
theorem cast_matrix {M : SquareMatrix k ℚ} (h : IsSubcubeMatrix M) (hu : M.det ≠ 0) :
    let N := (Rat.castHom ℝ).mapMatrix M
    IsSubcubeMatrix N ∧ N.det ≠ 0 ∧ ∀ a b, N⁻¹ a b = (M⁻¹ a b : ℝ) := by
  let f := Rat.castHom ℝ
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨p,hp⟩ := h i
    refine ⟨p,fun a => ?_⟩
    change f (M i a) = _
    rw [hp]
    split <;> simp
  · rw [← RingHom.map_det]
    exact map_ne_zero_of_mem_nonZeroDivisors _ f.injective (mem_nonZeroDivisors_of_ne_zero hu)
  · intro a b
    change (f.mapMatrix M)⁻¹ a b = f (M⁻¹ a b)
    rw [Matrix.inv_def,Matrix.inv_def,← f.map_det,← f.map_adjugate,
      Ring.inverse_eq_inv,Ring.inverse_eq_inv,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,map_mul,map_inv₀]
    rfl

/-- The maximum is taken over actual nonsingular Boolean subcube matrices. -/
def entries (k : ℕ) : Set ℝ :=
  {t | ∃ (M : SquareMatrix k ℝ) (a b : Vertex k),
    IsSubcubeMatrix M ∧ M.det ≠ 0 ∧ t = |M⁻¹ a b|}

def chi_cube (k : ℕ) : ℝ := sSup (entries k)

lemma one_entry (k : ℕ) : 1 ∈ entries k := by
  let a : Vertex k := fun _ => false
  exact ⟨1,a,a,identity_subcube k,by simp,by simp⟩

lemma entries_bound (k : ℕ) : ∀ t ∈ entries k, t ≤ (SmithMarkov.cap k : ℝ) := by
  rintro _ ⟨M,a,b,h,hu,rfl⟩
  exact subcube_inverse_upper h hu a b

lemma entry_le_chi {t : ℝ} (ht : t ∈ entries k) : t ≤ chi_cube k :=
  le_csSup ⟨_,entries_bound k⟩ ht

lemma chi_upper (k : ℕ) : chi_cube k ≤ (SmithMarkov.cap k : ℝ) :=
  csSup_le ⟨_,one_entry k⟩ (entries_bound k)

lemma chi_ge_one (k : ℕ) : 1 ≤ chi_cube k := entry_le_chi (one_entry k)

section Seed
open Gamma Gamma.Dense

lemma parity_abs {Y : Type} [Box Y] (y : Y) : |parity y| = 1 := by
  rcases sq_eq_one_iff.mp (show parity y ^ 2 = 1 by rw [sq,parity_sq]) with h|h <;>
    simp [h]

/-- Checkerboard coordinates turn every Dense test into a signed subcube.
The anchor is a singleton, so the resulting inverse entry is exactly H in modulus. -/
theorem seed_inverse {s H : ℕ} (seed : Gamma.Dense.Seed k s H) :
    ∃ (M : SquareMatrix k ℚ) (a b : Vertex k),
      IsSubcubeMatrix M ∧ M.det ≠ 0 ∧ |M⁻¹ a b| = (H : ℚ) := by
  obtain ⟨Y,box,fy,v,i,o,_,_,dim,_,_,_,_,vi,vo,rig,_⟩ := seed
  let e : Ix Y ≃ Fin k := Fintype.equivFinOfCardEq dim
  let E : Y ≃ Bin k := enc.trans (e.arrowCongr (Equiv.refl _))
  let F := E.trans (bits k)
  let u := fun a => parity (F.symm a) * v (F.symm a)
  have uf (y) : u (F y) = parity y * v y := by simp [u]
  have ui : |u (F i)| = 1 := by rw [uf,vi,mul_one,parity_abs]
  have uo : |u (F o)| = (H : ℚ) := by rw [uf,vo,abs_mul,parity_abs,one_mul,abs_of_nonneg (by positivity)]
  let r : Vertex k → ℚ := Pi.single (F i) (1 : ℚ)
  have re (w : Vertex k → ℚ) : r ⬝ᵥ w = w (F i) := by
    simp [r,dotProduct,Pi.single_apply,ite_mul]
  have rn : r ⬝ᵥ u ≠ 0 := by rw [re]; exact abs_ne_zero.mp (by rw [ui]; norm_num)
  have rigid (w : Vertex k → ℚ)
      (zero : ∀ t, IsSubcubeRow t → t ⬝ᵥ u = 0 → t ⬝ᵥ w = 0)
      (anchor : r ⬝ᵥ w = 0) : w = 0 := by
    let z := fun y => parity y * w (F y)
    have keeps : Keeps v z := by
      intro t ht hv
      obtain ⟨p,c,hc⟩ := normalize ht
      let x : X k := p ∘ e.symm
      have ep (y : Y) : coeff p (enc y) = (Bmat k x (E y) : ℚ) := by
        unfold coeff Bmat
        rw [Int.cast_prod]
        apply Fintype.prod_equiv e
        intro j
        simp [E,x]
      have eval (q : Vertex k → ℚ) :
          (∑ y, t y * (parity y * q (F y))) = c * extend q x := by
        unfold extend
        rw [← Equiv.sum_comp E,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [hc,test,ep]
        change c * (_ * parity y) * (parity y * q (F y)) = c * (_ * q (F y))
        linear_combination c * (Bmat k x (E y) : ℚ) * q (F y) * parity_sq y
      have eu := eval u
      have cancel (y) : parity y * u (F y) = v y := by rw [uf,← mul_assoc,parity_sq,one_mul]
      simp only [cancel,hv,extend_face] at eu
      change (∑ y, t y * (parity y * w (F y))) = 0
      rw [eval,extend_face]
      rw [← mul_assoc] at eu ⊢
      rcases mul_eq_zero.mp eu.symm with hz|hz
      · rw [hz,zero_mul]
      rw [zero _ ((subcube_iff _).mpr ⟨x,rfl⟩) hz,mul_zero]
    rw [re] at anchor
    have hz := rig z keeps (by simp [z,anchor])
    funext a
    obtain ⟨y,rfl⟩ := F.surjective a
    have ne : parity y ≠ 0 := abs_ne_zero.mp (by rw [parity_abs]; norm_num)
    exact (mul_eq_zero.mp (show parity y * w (F y) = 0 from congrFun hz y)).resolve_left ne
  obtain ⟨M,b,h,hu,hb⟩ := inverse_of_rigidity u r (singleton_row _) rn rigid
  exact ⟨M,F o,b,h,hu,by rw [hb,abs_div,re,ui,uo,div_one]⟩

end Seed

/-- A single rational matrix and its real scalar extension witness the same gain. -/
theorem subcube_inverse_lower (k : ℕ) (hk : 32 ≤ k) :
    ∃ (e : ℕ) (M : SquareMatrix k ℚ) (a b : Vertex k),
      (k+10)*2^k ≤ 5300*e ∧ IsSubcubeMatrix M ∧ M.det ≠ 0 ∧ |M⁻¹ a b| = 8^e ∧
      let N := (Rat.castHom ℝ).mapMatrix M
      IsSubcubeMatrix N ∧ N.det ≠ 0 ∧ |N⁻¹ a b| = 8^e ∧
      3 * ((k : ℝ)+10) * 2^k / 5300 ≤ Real.logb 2 |N⁻¹ a b| := by
  obtain ⟨e,seed,bound⟩ := ExternalEight.eight_seed k hk
  obtain ⟨M,a,b,h,hu,hab⟩ := seed_inverse seed
  obtain ⟨hN,hNu,hcast⟩ := cast_matrix h hu
  let N := (Rat.castHom ℝ).mapMatrix M
  have he : |N⁻¹ a b| = 8^e := by rw [hcast]; exact_mod_cast hab
  refine ⟨e,M,a,b,bound,h,hu,by exact_mod_cast hab,hN,hNu,he,?_⟩
  rw [he,show (8 : ℝ) = 2^3 by norm_num,← pow_mul,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num),mul_one]
  apply (div_le_iff₀ (by positivity)).mpr
  have t : 3*(k+10)*2^k ≤ 3*e*5300 := by
    calc
      _ = 3*((k+10)*2^k) := by ring
      _ ≤ 3*(5300*e) := Nat.mul_le_mul_left 3 bound
      _ = _ := by ring
  exact_mod_cast t

theorem subcube_inverse_lower_rat (k : ℕ) (hk : 32 ≤ k) :
    ∃ (e : ℕ) (M : SquareMatrix k ℚ) (a b : Vertex k),
      (k+10)*2^k ≤ 5300*e ∧ IsSubcubeMatrix M ∧ M.det ≠ 0 ∧ |M⁻¹ a b| = 8^e ∧
      3 * ((k : ℝ)+10) * 2^k / 5300 ≤ Real.logb 2 |(M⁻¹ a b : ℝ)| ∧
      3 / 5300 ≤ Real.logb 2 |(M⁻¹ a b : ℝ)| / ((k : ℝ) * 2^k) := by
  obtain ⟨e,M,a,b,bound,h,hu,hgain,_,_,_,low⟩ := subcube_inverse_lower k hk
  rw [(cast_matrix h hu).2.2] at low
  refine ⟨e,M,a,b,bound,h,hu,hgain,low,?_⟩
  have hp : 0 < k := by omega
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (by linarith only [show (0:ℝ) ≤ 2^k by positivity]) low

lemma entries_finite (k : ℕ) : (entries k).Finite := by
  let val (p : (Vertex k → X k) × Vertex k × Vertex k) :=
    |(Matrix.of fun i => faceRow ℝ (p.1 i))⁻¹ p.2.1 p.2.2|
  apply (Set.finite_range val).subset
  rintro _ ⟨M,a,b,h,_,rfl⟩
  choose x hx using fun i => (subcube_iff _).mp (h i)
  have he : M = Matrix.of fun i => faceRow ℝ (x i) := by ext i j; rw [hx]; rfl
  exact ⟨(x,a,b),by rw [he]⟩

theorem chi_attained (k : ℕ) : chi_cube k ∈ entries k :=
  Set.Nonempty.csSup_mem ⟨1,one_entry k⟩ (entries_finite k)

/-- The real maximum is also a rational maximum. -/
theorem chi_attained_rat (k : ℕ) :
    ∃ (M : SquareMatrix k ℚ) (a b : Vertex k), IsSubcubeMatrix M ∧ M.det ≠ 0 ∧
      chi_cube k = |(M⁻¹ a b : ℝ)| := by
  obtain ⟨N,a,b,h,hu,he⟩ := chi_attained k
  choose x hx using fun i => (subcube_iff _).mp (h i)
  let M := Matrix.of fun i => faceRow ℚ (x i)
  have hM : IsSubcubeMatrix M := fun i => (subcube_iff _).mpr ⟨x i,rfl⟩
  have e : (Rat.castHom ℝ).mapMatrix M = N := by
    ext i j
    rw [hx]
    change (faceRow ℚ (x i) j : ℝ) = faceRow ℝ (x i) j
    unfold faceRow
    split <;> simp
  have hm : M.det ≠ 0 := by
    intro hz
    apply hu
    rw [← e,← RingHom.map_det,hz,map_zero]
  exact ⟨M,a,b,hM,hm,by rw [← (cast_matrix hM hm).2.2,e,he]⟩

theorem rat_entry_le_chi {M : SquareMatrix k ℚ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) : |(M⁻¹ a b : ℝ)| ≤ chi_cube k := by
  obtain ⟨hN,hNu,e⟩ := cast_matrix h hu
  rw [← e]
  exact entry_le_chi ⟨_,a,b,hN,hNu,rfl⟩

open private SmithMarkov.log_cap from Growth in
lemma cap_log (k : ℕ) : Real.logb 2 (SmithMarkov.cap k) ≤
    Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k := by
  by_cases hk : k = 0
  · subst k
    norm_num [SmithMarkov.cap]
  have hc : (0 : ℝ) < SmithMarkov.cap k :=
    lt_of_lt_of_le zero_lt_one ((chi_ge_one k).trans (chi_upper k))
  rw [mul_assoc]
  exact SmithMarkov.log_cap k (Nat.pos_of_ne_zero hk) (by exact_mod_cast hc)

lemma log_le_of_cap {t : ℝ} (ht : 0 ≤ t) (h : t ≤ SmithMarkov.cap k) :
    Real.logb 2 t ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k := by
  rcases ht.eq_or_lt with he|hp
  · rw [← he,Real.logb_zero]
    have := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 4/3)
    positivity
  exact (Real.logb_le_logb_of_le (by norm_num) hp h).trans (cap_log k)

theorem subcube_inverse_log_upper {M : SquareMatrix k ℝ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) :
    Real.logb 2 |M⁻¹ a b| ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k :=
  log_le_of_cap (abs_nonneg _) (subcube_inverse_upper h hu a b)

theorem subcube_inverse_log_upper_rat {M : SquareMatrix k ℚ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) :
    Real.logb 2 |(M⁻¹ a b : ℝ)| ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k := by
  obtain ⟨hN,hNu,e⟩ := cast_matrix h hu
  rw [← e]
  exact subcube_inverse_log_upper hN hNu a b

theorem cap_pow (k : ℕ) : (SmithMarkov.cap k : ℝ) ≤ (4/3 : ℝ)^(k * 2^(k-2)) := by
  have hc : (0 : ℝ) < SmithMarkov.cap k :=
    lt_of_lt_of_le zero_lt_one ((chi_ge_one k).trans (chi_upper k))
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) hc (by positivity)).mp
  refine (cap_log k).trans ?_
  rw [Real.logb_pow]
  push_cast
  have hp := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 4/3)
  have he : (2 : ℝ)^k ≤ 2^(k-2)*4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * (2^(k-2)*4) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem subcube_inverse_pow_rat {M : SquareMatrix k ℚ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) :
    |M⁻¹ a b| ≤ (4/3 : ℚ)^(k * 2^(k-2)) := by
  apply (subcube_inverse_upper h hu a b).trans
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact cap_pow k

theorem subcube_inverse_pow {M : SquareMatrix k ℝ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (a b : Vertex k) :
    |M⁻¹ a b| ≤ (4/3 : ℝ)^(k * 2^(k-2)) :=
  (subcube_inverse_upper h hu a b).trans (cap_pow k)

theorem chi_cube_log_bounds (k : ℕ) (hk : 32 ≤ k) :
    3 * ((k : ℝ)+10) * 2^k / 5300 ≤ Real.logb 2 (chi_cube k) ∧
    Real.logb 2 (chi_cube k) ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k := by
  obtain ⟨e,M,a,b,_,_,_,_,h,hu,he,low⟩ := subcube_inverse_lower k hk
  refine ⟨low.trans (Real.logb_le_logb_of_le (by norm_num) ?_
    (entry_le_chi ⟨_,a,b,h,hu,rfl⟩)),log_le_of_cap (zero_le_one.trans (chi_ge_one k)) (chi_upper k)⟩
  rw [he]
  positivity

theorem chi_cube_interval (k : ℕ) (hk : 32 ≤ k) :
    3 / 5300 ≤ Real.logb 2 (chi_cube k) / ((k : ℝ) * 2^k) ∧
    Real.logb 2 (chi_cube k) / ((k : ℝ) * 2^k) ≤ Real.logb 2 (4/3) / 4 := by
  have hp : 0 < k := by omega
  obtain ⟨hl,hu⟩ := chi_cube_log_bounds k hk
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),← mul_assoc,← mul_assoc]
  exact ⟨le_trans (by linarith only [show (0:ℝ) ≤ 2^k by positivity]) hl,hu⟩

theorem chi_cube_theta :
    (fun k : ℕ => Real.logb 2 (chi_cube k)) =Θ[atTop] (fun k => (k : ℝ) * 2^k) := by
  constructor
  · refine isBigO_iff.mpr ⟨Real.logb 2 (4/3) / 4,?_⟩
    filter_upwards [eventually_ge_atTop 32] with k hk
    have pos := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (chi_ge_one k)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg pos, abs_of_nonneg (by positivity),
      ← mul_assoc]
    exact (chi_cube_log_bounds k hk).2
  refine isBigO_iff.mpr ⟨(3/5300 : ℝ)⁻¹,?_⟩
  filter_upwards [eventually_ge_atTop 32] with k hk
  have hp : 0 < k := by omega
  have pos := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (chi_ge_one k)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg pos,
    le_inv_mul_iff₀ (by positivity)]
  exact (le_div_iff₀ (by positivity)).mp (chi_cube_interval k hk).1

/-! ## Circuits of the ternary line-sum space -/

/-- The value of the base cell on axis i is ignored, so all three
representatives of each line impose the very same equation. -/
def InKerA (z : X k → ℝ) : Prop :=
  ∀ i x, ∑ t : Fin 3, z (Function.update x i t) = 0

lemma kernel_iff {z : X k → ℝ} : InKerA z ↔ kerR z := by
  simp only [InKerA,Fin.sum_univ_three,kerR]

/-- Exactly one row per axis and assignment of all remaining coordinates. -/
abbrev LineIndex (k : ℕ) := Fin k × X (k-1)

theorem line_count (k : ℕ) : Fintype.card (LineIndex k) = k * 3^(k-1) := by
  simp [LineIndex,X,T]

def lineMatrix : (k : ℕ) → Matrix (LineIndex k) (X k) ℝ
  | 0 => Matrix.of fun p _ => Fin.elim0 p.1
  | _+1 => Matrix.of fun p x => if p.1.removeNth x = p.2 then 1 else 0

theorem lineMatrix_apply {n : ℕ} (z : X (n+1) → ℝ) (i : Fin (n+1)) (y : X n) :
    (lineMatrix (n+1) *ᵥ z) (i,y) =
      ∑ t : T, z (i.insertNth (α := fun _ => T) t y) := by
  change (∑ x : X (n+1), (if i.removeNth x = y then (1:ℝ) else 0) * z x) = _
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (n+1) => T) i),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  change (∑ u : X n, (if i.removeNth (i.insertNth (α := fun _ => T) t u) = y
      then (1:ℝ) else 0) * z (i.insertNth (α := fun _ => T) t u)) = _
  simp [ite_mul]

theorem inKerA_iff_mulVec (z : X k → ℝ) : InKerA z ↔ lineMatrix k *ᵥ z = 0 := by
  cases k with
  | zero =>
    exact ⟨fun _ => funext fun p => Fin.elim0 p.1,fun _ i => Fin.elim0 i⟩
  | succ n =>
    constructor
    · intro h
      funext ⟨i,y⟩
      rw [lineMatrix_apply]
      simpa only [Fin.update_insertNth, Pi.zero_apply] using! h i (i.insertNth (α := fun _ => T) 0 y)
    intro h i x
    have e := congrFun h (i,i.removeNth x)
    simpa only [lineMatrix_apply, Pi.zero_apply, Fin.insertNth_removeNth] using! e

def CircuitIn (W : (X k → ℝ) → Prop) (z : X k → ℝ) : Prop :=
  z ≠ 0 ∧ W z ∧ ∀ w, w ≠ 0 → W w →
    Function.support w ⊆ Function.support z → Function.support z ⊆ Function.support w

def IsCircuit (z : X k → ℝ) : Prop := CircuitIn InKerA z

def ratios (z : X k → ℝ) : Set ℝ :=
  {t | ∃ u v, z u ≠ 0 ∧ z v ≠ 0 ∧ t = |z u / z v|}

def circuitRatio (z : X k → ℝ) : ℝ := sSup (ratios z)

def kappaW (k : ℕ) : ℝ := sSup {t | ∃ z : X k → ℝ, IsCircuit z ∧ t = circuitRatio z}

/-- Positive diagonal images of the zero-line-sum space. -/
def scaledSpace (D w : X k → ℝ) : Prop := ∃ z, InKerA z ∧ w = D * z

def kappaScaled (D : X k → ℝ) : ℝ :=
  sSup {t | ∃ w, CircuitIn (scaledSpace D) w ∧ t = circuitRatio w}

def kappaW_star (k : ℕ) : ℝ :=
  sInf {t | ∃ D : X k → ℝ, (∀ x, 0 < D x) ∧ t = kappaScaled D}

variable {z w : X k → ℝ}

lemma ratios_finite (z : X k → ℝ) : (ratios z).Finite := by
  apply (Set.finite_range (fun p : X k × X k => |z p.1 / z p.2|)).subset
  rintro _ ⟨u,v,_,_,rfl⟩
  exact ⟨(u,v),rfl⟩

lemma ratio_attained (h : z ≠ 0) : circuitRatio z ∈ ratios z := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp h
  exact Set.Nonempty.csSup_mem ⟨_,u,u,hu,hu,rfl⟩ (ratios_finite z)

lemma ratio_le {u v : X k} (hu : z u ≠ 0) (hv : z v ≠ 0) :
    |z u / z v| ≤ circuitRatio z :=
  le_csSup (ratios_finite z).bddAbove ⟨u,v,hu,hv,rfl⟩

/-- An independent transposition of levels on each axis. -/
def flip (u v x : X k) : X k := fun i => Equiv.swap (u i) (v i) (x i)

lemma flip_left (u v : X k) : flip u v u = v := by funext i; simp [flip]
lemma flip_right (u v : X k) : flip u v v = u := by funext i; simp [flip]
lemma flip_twice (u v x : X k) : flip u v (flip u v x) = x := by funext i; simp [flip]

lemma flip_ker (hz : InKerA z) (u v : X k) : InKerA (z ∘ flip u v) := by
  intro i x
  have he (t : T) : flip u v (Function.update x i t) =
      Function.update (flip u v x) i (Equiv.swap (u i) (v i) t) := by
    funext j
    by_cases h : j = i <;> simp [h,flip]
  simp only [Function.comp_apply,he]
  exact (Equiv.sum_comp (Equiv.swap (u i) (v i))
    (fun t => z (Function.update (flip u v x) i t))).trans (hz i _)

lemma flip_ne_zero (hz : z ≠ 0) (u v : X k) : z ∘ flip u v ≠ 0 := by
  intro he
  apply hz
  funext x
  simpa only [Function.comp_apply,flip_twice,Pi.zero_apply] using congrFun he (flip u v x)

theorem flip_circuit (hz : IsCircuit z) (u v : X k) : IsCircuit (z ∘ flip u v) := by
  refine ⟨flip_ne_zero hz.1 u v,flip_ker hz.2.1 u v,?_⟩
  intro w nw kw sub x hx
  have hs : Function.support (w ∘ flip u v) ⊆ Function.support z := by
    intro y hy
    have hh : z (flip u v (flip u v y)) ≠ 0 := sub (show flip u v y ∈ Function.support w from hy)
    rwa [flip_twice] at hh
  have h : w (flip u v (flip u v x)) ≠ 0 :=
    hz.2.2 _ (flip_ne_zero nw u v) (flip_ker kw u v) hs (show flip u v x ∈ Function.support z from hx)
  rwa [flip_twice] at h

lemma face_zero (v : Vertex k → ℝ) (x : X k) :
    extend v x = 0 ↔ faceRow ℝ x ⬝ᵥ v = 0 := by
  rw [← abs_eq_zero,abs_extend,abs_eq_zero]

/-- At a prescribed nonzero denominator cell, the zero rows and that
cell separate vectors, by support minimality. -/
theorem circuit_binary_entry (hz : IsCircuit z) (a : Vertex k) {y : X k} (hy : z y ≠ 0) :
    |z (cell a) / z y| ∈ entries k := by
  let v := z ∘ cell
  have ev : extend v = z := extend_restrict (kernel_iff.mp hz.2.1)
  have hn : faceRow ℝ y ⬝ᵥ v ≠ 0 := by rw [ne_eq,← face_zero,ev]; exact hy
  have rig (w : Vertex k → ℝ)
      (zero : ∀ s, IsSubcubeRow s → s ⬝ᵥ v = 0 → s ⬝ᵥ w = 0)
      (anchor : faceRow ℝ y ⬝ᵥ w = 0) : w = 0 := by
    have sub : Function.support (extend w) ⊆ Function.support z := by
      intro x hx
      change z x ≠ 0
      intro he
      rw [← ev] at he
      exact hx ((face_zero w x).mpr (zero _ ((subcube_iff _).mpr ⟨x,rfl⟩)
        ((face_zero v x).mp he)))
    have ew : extend w = 0 := by
      by_contra ne
      exact hz.2.2 _ ne (kernel_iff.mpr (extend_ker w)) sub
        (show y ∈ Function.support z from hy) ((face_zero _ _).mpr anchor)
    funext b
    rw [← extend_cell w b, ew]
    rfl
  obtain ⟨M,b,h,hu,hb⟩ := inverse_of_rigidity v (faceRow ℝ y)
    ((subcube_iff _).mpr ⟨y,rfl⟩) hn rig
  refine ⟨M,a,b,h,hu,?_⟩
  rw [hb,abs_div,abs_div,← abs_extend,ev]
  rfl

/-- Move the numerator to a binary cell. The denominator moves along with it. -/
theorem circuit_entry (hz : IsCircuit z) (x : X k) {y : X k} (hy : z y ≠ 0) :
    |z x / z y| ∈ entries k := by
  let a : Vertex k := fun _ => false
  let u := cell a
  have ne : (z ∘ flip u x) (flip u x y) ≠ 0 := by
    simp only [Function.comp_apply,flip_twice,hy,ne_eq,not_false_eq_true]
  have h := circuit_binary_entry (flip_circuit hz u x) a ne
  change |z (flip u x u) / z (flip u x (flip u x y))| ∈ entries k at h
  rwa [flip_left,flip_twice] at h

lemma circuitRatio_le_chi (hz : IsCircuit z) : circuitRatio z ≤ chi_cube k := by
  obtain ⟨x,y,_,hy,e⟩ := ratio_attained hz.1
  rw [e]
  exact entry_le_chi (circuit_entry hz x hy)

lemma extend_smul (v : Vertex k → ℝ) (c : ℝ) :
    extend (c • v) = c • extend v := by
  funext x
  simp only [extend,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Every inverse column, including its zero entries, extends to a circuit
with a distinguished unit cell. -/
theorem inverse_column_circuit {M : SquareMatrix k ℝ} (h : IsSubcubeMatrix M)
    (hu : M.det ≠ 0) (b : Vertex k) :
    IsCircuit (extend (M⁻¹.col b)) ∧ ∃ y, |extend (M⁻¹.col b) y| = 1 := by
  choose x hx using fun i => (subcube_iff _).mp (h i)
  let v := M⁻¹.col b
  have inv : IsUnit M.det := isUnit_iff_ne_zero.mpr hu
  have ev : M *ᵥ v = Pi.single b 1 := by
    unfold v
    rw [← mulVec_single_one,mulVec_mulVec,mul_nonsing_inv _ inv,one_mulVec]
  have val (u : Vertex k → ℝ) (i) : |extend u (x i)| = |(M *ᵥ u) i| := by
    rw [abs_extend,← hx]
    rfl
  have unit : |extend v (x b)| = 1 := by rw [val,ev]; simp
  refine ⟨⟨?_,kernel_iff.mpr (extend_ker v),?_⟩,x b,unit⟩
  · intro he
    change extend v = 0 at he
    simp [he] at unit
  intro w nw kw sub
  let u := w ∘ cell
  have eu : extend u = w := extend_restrict (kernel_iff.mp kw)
  let c := (M *ᵥ u) b
  have eq : M *ᵥ u = M *ᵥ (c • v) := by
    rw [mulVec_smul,ev]
    funext j
    by_cases hj : j = b
    · simp [hj,c]
    have zero : extend v (x j) = 0 := by
      rw [← abs_eq_zero,val,ev]
      simp [hj]
    have zw : w (x j) = 0 := by
      by_contra ne
      exact sub (show x j ∈ Function.support w from ne) zero
    have zj : (M *ᵥ u) j = 0 := by rw [← abs_eq_zero,← val,eu,zw,abs_zero]
    simp [zj,hj]
  have uv := Matrix.mulVec_injective_of_isUnit ((M.isUnit_iff_isUnit_det).mpr inv) eq
  have ew : w = c • extend v := by rw [← eu,uv,extend_smul]
  have nc : c ≠ 0 := fun he => nw (by rw [ew,he,zero_smul])
  intro y hy
  change w y ≠ 0
  rw [ew,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero nc hy

theorem entry_circuit {t : ℝ} (ht : t ∈ entries k) (hp : 0 < t) :
    ∃ z : X k → ℝ, IsCircuit z ∧ t ∈ ratios z := by
  obtain ⟨M,a,b,h,hu,rfl⟩ := ht
  obtain ⟨hz,y,hy⟩ := inverse_column_circuit h hu b
  refine ⟨_,hz,cell a,y,?_,abs_ne_zero.mp (by rw [hy]; norm_num),?_⟩
  · rw [extend_cell]
    exact abs_pos.mp hp
  rw [abs_div,extend_cell,hy,div_one]
  rfl

theorem circuit_max (k : ℕ) :
    ∃ z : X k → ℝ, IsCircuit z ∧ circuitRatio z = chi_cube k := by
  obtain ⟨z,hz,h⟩ := entry_circuit (chi_attained k) (zero_lt_one.trans_le (chi_ge_one k))
  exact ⟨z,hz,le_antisymm (circuitRatio_le_chi hz) (le_csSup (ratios_finite z).bddAbove h)⟩

theorem kappaW_eq_chi_cube (k : ℕ) : kappaW k = chi_cube k := by
  obtain ⟨z,hz,e⟩ := circuit_max k
  have ub : ∀ t ∈ {t | ∃ w : X k → ℝ, IsCircuit w ∧ t = circuitRatio w}, t ≤ chi_cube k := by
    rintro _ ⟨w,hw,rfl⟩
    exact circuitRatio_le_chi hw
  exact le_antisymm (csSup_le ⟨_,z,hz,rfl⟩ ub) (le_csSup ⟨_,ub⟩ ⟨z,hz,e.symm⟩)

/-! ## Diagonal scaling -/

variable {D : X k → ℝ}

lemma scaled_support (hD : ∀ x, 0 < D x) (z : X k → ℝ) :
    Function.support (D * z) = Function.support z := by
  ext x
  simp [Function.mem_support,(hD x).ne']

lemma scaled_nonzero (hD : ∀ x, 0 < D x) (hz : z ≠ 0) : D * z ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hz
  exact fun e => mul_ne_zero (hD x).ne' hx (congrFun e x)

/-- Invertible diagonal changes carry precisely the support-minimal vectors
to the support-minimal vectors of the image space. -/
theorem scaled_circuit_iff (hD : ∀ x, 0 < D x) :
    CircuitIn (scaledSpace D) w ↔ ∃ z, IsCircuit z ∧ w = D * z := by
  constructor
  · rintro ⟨nw,⟨z,kz,rfl⟩,minimal⟩
    refine ⟨z,⟨fun e => nw (by rw [e,mul_zero]),kz,?_⟩,rfl⟩
    intro u nu ku sub
    have hh := minimal (D * u) (scaled_nonzero hD nu) ⟨u,ku,rfl⟩
    simp only [scaled_support hD] at hh
    exact hh sub
  rintro ⟨z,hz,rfl⟩
  refine ⟨scaled_nonzero hD hz.1,⟨z,hz.2.1,rfl⟩,?_⟩
  rintro _ nw ⟨u,ku,rfl⟩ sub
  rw [scaled_support hD,scaled_support hD] at sub ⊢
  exact hz.2.2 _ (fun e => nw (by rw [e,mul_zero])) ku sub

lemma scaled_ratio (hD : ∀ x, 0 < D x) (z : X k → ℝ) (x y : X k) :
    |(D * z) x / (D * z) y| = D x / D y * |z x / z y| := by
  rw [Pi.mul_apply,Pi.mul_apply,mul_div_mul_comm,abs_mul,abs_div,
    abs_of_pos (hD x),abs_of_pos (hD y)]

/-- Finiteness prevents the conditional supremum from hiding unbounded data. -/
lemma scaled_values_finite (hD : ∀ x, 0 < D x) :
    {t | ∃ w, CircuitIn (scaledSpace D) w ∧ t = circuitRatio w}.Finite := by
  let : Fintype (entries k) := (entries_finite k).fintype
  let f (p : X k × X k × ↥(entries k)) := D p.1 / D p.2.1 * p.2.2.val
  apply (Set.finite_range f).subset
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,y,_,hy,e⟩ := ratio_attained hw.1
  obtain ⟨z,hz,rfl⟩ := (scaled_circuit_iff hD).mp hw
  have ny : z y ≠ 0 := fun h => hy (by simp [h])
  exact ⟨(x,y,⟨_,circuit_entry hz x ny⟩),by rw [e,scaled_ratio hD]⟩

lemma le_scaled (hD : ∀ x, 0 < D x) (hz : IsCircuit z) {x y : X k}
    (hx : z x ≠ 0) (hy : z y ≠ 0) (hxy : D y ≤ D x) :
    |z x / z y| ≤ kappaScaled D := by
  have hs : CircuitIn (scaledSpace D) (D * z) := (scaled_circuit_iff hD).mpr ⟨_,hz,rfl⟩
  have bound : circuitRatio (D * z) ≤ kappaScaled D :=
    le_csSup (scaled_values_finite hD).bddAbove ⟨_,hs,rfl⟩
  have nx : (D * z) x ≠ 0 := mul_ne_zero (hD x).ne' hx
  have ny : (D * z) y ≠ 0 := mul_ne_zero (hD y).ne' hy
  refine le_trans ?_ ((ratio_le nx ny).trans bound)
  rw [scaled_ratio hD]
  exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_div (hD y)).mpr hxy)

/-- Whichever cell has larger scale can be used as numerator by simultaneous
level swaps. No hypothesis on ratios of the positive scales is required. -/
theorem kappaW_le_scaled (hD : ∀ x, 0 < D x) : kappaW k ≤ kappaScaled D := by
  obtain ⟨z,hz,e⟩ := circuit_max k
  obtain ⟨x,y,hx,hy,r⟩ := ratio_attained hz.1
  rw [kappaW_eq_chi_cube,← e,r]
  rcases le_total (D y) (D x) with h|h
  · exact le_scaled hD hz hx hy h
  have nx : (z ∘ flip x y) y ≠ 0 := by rw [Function.comp_apply,flip_right]; exact hx
  have ny : (z ∘ flip x y) x ≠ 0 := by rw [Function.comp_apply,flip_left]; exact hy
  simpa only [Function.comp_apply,flip_left,flip_right] using
    le_scaled hD (flip_circuit hz x y) nx ny h

theorem kappaScaled_one (k : ℕ) : kappaScaled (1 : X k → ℝ) = kappaW k := by
  have eq : scaledSpace (1 : X k → ℝ) = InKerA := by
    funext w
    apply propext
    simp [scaledSpace]
  rw [kappaScaled,eq]
  rfl

theorem kappaW_star_eq_kappaW (k : ℕ) : kappaW_star k = kappaW k := by
  let S := {t | ∃ D : X k → ℝ, (∀ x, 0 < D x) ∧ t = kappaScaled D}
  have mem : kappaW k ∈ S := ⟨1,fun _ => zero_lt_one,(kappaScaled_one k).symm⟩
  have lower : ∀ t ∈ S, kappaW k ≤ t := by
    rintro _ ⟨D,hD,rfl⟩
    exact kappaW_le_scaled hD
  exact le_antisymm (csInf_le ⟨_,lower⟩ mem) (le_csInf ⟨_,mem⟩ lower)

theorem kappaW_star_eq_chi_cube (k : ℕ) : kappaW_star k = chi_cube k :=
  (kappaW_star_eq_kappaW k).trans (kappaW_eq_chi_cube k)

theorem kappaW_star_log_bounds (k : ℕ) (hk : 32 ≤ k) :
    3 * ((k : ℝ)+10) * 2^k / 5300 ≤ Real.logb 2 (kappaW_star k) ∧
    Real.logb 2 (kappaW_star k) ≤ Real.logb 2 (4/3) / 4 * (k : ℝ) * 2^k := by
  rw [kappaW_star_eq_chi_cube]
  exact chi_cube_log_bounds k hk

theorem kappaW_star_interval (k : ℕ) (hk : 32 ≤ k) :
    3 / 5300 ≤ Real.logb 2 (kappaW_star k) / ((k : ℝ) * 2^k) ∧
    Real.logb 2 (kappaW_star k) / ((k : ℝ) * 2^k) ≤ Real.logb 2 (4/3) / 4 := by
  rw [kappaW_star_eq_chi_cube]
  exact chi_cube_interval k hk

theorem kappaW_star_theta :
    (fun k : ℕ => Real.logb 2 (kappaW_star k)) =Θ[atTop] (fun k => (k : ℝ) * 2^k) := by
  simp only [kappaW_star_eq_chi_cube]
  exact chi_cube_theta

/- Audit every declaration, including the definitions of the extrema. -/
#print axioms Vertex
#print axioms SquareMatrix
#print axioms vertex_count
#print axioms IsSubcubeRow
#print axioms IsSubcubeMatrix
#print axioms bits
#print axioms pattern
#print axioms faceRow
#print axioms subcube_iff
#print axioms singleton_row
#print axioms identity_subcube
#print axioms orientation
#print axioms abs_orientation
#print axioms signed_row
#print axioms extend
#print axioms cell
#print axioms extend_cell
#print axioms extend_restrict
#print axioms extend_ker
#print axioms extend_face
#print axioms abs_extend
#print axioms inverse_of_rigidity
#print axioms subcube_determinant
#print axioms subcube_det_ge_one
#print axioms subcube_inverse_upper
#print axioms cast_matrix
#print axioms entries
#print axioms chi_cube
#print axioms one_entry
#print axioms entries_bound
#print axioms entry_le_chi
#print axioms chi_upper
#print axioms chi_ge_one
#print axioms parity_abs
#print axioms seed_inverse
#print axioms subcube_inverse_lower
#print axioms subcube_inverse_lower_rat
#print axioms entries_finite
#print axioms chi_attained
#print axioms chi_attained_rat
#print axioms rat_entry_le_chi
#print axioms cap_log
#print axioms log_le_of_cap
#print axioms subcube_inverse_log_upper
#print axioms subcube_inverse_log_upper_rat
#print axioms cap_pow
#print axioms subcube_inverse_pow_rat
#print axioms subcube_inverse_pow
#print axioms chi_cube_log_bounds
#print axioms chi_cube_interval
#print axioms chi_cube_theta
#print axioms InKerA
#print axioms kernel_iff
#print axioms LineIndex
#print axioms line_count
#print axioms lineMatrix
#print axioms lineMatrix_apply
#print axioms inKerA_iff_mulVec
#print axioms CircuitIn
#print axioms IsCircuit
#print axioms ratios
#print axioms circuitRatio
#print axioms kappaW
#print axioms scaledSpace
#print axioms kappaScaled
#print axioms kappaW_star
#print axioms ratios_finite
#print axioms ratio_attained
#print axioms ratio_le
#print axioms flip
#print axioms flip_left
#print axioms flip_right
#print axioms flip_twice
#print axioms flip_ker
#print axioms flip_ne_zero
#print axioms flip_circuit
#print axioms face_zero
#print axioms circuit_binary_entry
#print axioms circuit_entry
#print axioms circuitRatio_le_chi
#print axioms extend_smul
#print axioms inverse_column_circuit
#print axioms entry_circuit
#print axioms circuit_max
#print axioms kappaW_eq_chi_cube
#print axioms scaled_support
#print axioms scaled_nonzero
#print axioms scaled_circuit_iff
#print axioms scaled_ratio
#print axioms scaled_values_finite
#print axioms le_scaled
#print axioms kappaW_le_scaled
#print axioms kappaScaled_one
#print axioms kappaW_star_eq_kappaW
#print axioms kappaW_star_eq_chi_cube
#print axioms kappaW_star_log_bounds
#print axioms kappaW_star_interval
#print axioms kappaW_star_theta

end GammaCorollaries
