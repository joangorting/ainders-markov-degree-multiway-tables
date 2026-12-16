import Proof75
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Fiber75

/-!
# Matching Cramer/Leibniz Upper Bound and Doubly-Exponential Rate for D(k)

This file formalizes the matching upper bound from `astra75_src/AUDIT.md`
against the exact predicates `Fiber75.ker`, `Fiber75.norm1`, `Fiber75.fiber`,
`Fiber75.connects`, and `Fiber75.growth` from `Goal75.lean` / `Proof75.lean`:

1. `upper_connects`: for every `n : ℕ`, moves with `ker m` and `norm1 m ≤ 9^n * (2^n)!`
   connect every nonnegative fiber of identical `(n-1)`-way line sums.
2. `upper_finite`: that connecting move set is finite.
3. `minDegCap_le` and `minDegCap_ge`: defining `minDegCap n` as the least degree cap `B`
   whose moves (`norm1 m ≤ 2 * B`) connect every nonnegative fiber, we have
   `25 * 2^r * 8^(2^r) ≤ minDegCap (r + 5)` and `minDegCap n ≤ 9^n * (2^n)!`.
4. `tendsto_log2_log2_minDegCap`: `log₂ (log₂ (minDegCap k)) / k → 1` as `k → ∞`.
-/

/-- Binary index set `{0, 1}^n`. -/
abbrev Bin (n : ℕ) := Fin n → Fin 2

/-- Inclusion of binary words into ternary words `{0, 1, 2}^n`. -/
def binToX {n : ℕ} (b : Bin n) : X n := fun i => ⟨(b i).val, by omega⟩

/-- One-dimensional coordinate factor of the binary-to-ternary lifting matrix. -/
def binFactor (t : T) (b : Fin 2) : ℤ :=
  if t = 2 then -1 else if t.val = b.val then 1 else 0

/-- Binary-to-ternary lifting matrix `Bmat n : X n → Bin n → ℤ`, entries in `{-1, 0, 1}`. -/
def Bmat (n : ℕ) (x : X n) (b : Bin n) : ℤ :=
  ∏ i : Fin n, binFactor (x i) (b i)

private lemma abs_prod_int_le_one {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |f a| ≤ 1 := hf a (Finset.mem_insert_self a s)
    have h2 : |∏ i ∈ s, f i| ≤ 1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h1n : 0 ≤ |f a| := abs_nonneg _
    have h2n : 0 ≤ |∏ i ∈ s, f i| := abs_nonneg _
    nlinarith

private lemma binFactor_line_sum (b : Fin 2) :
    binFactor 0 b + binFactor 1 b + binFactor 2 b = 0 := by
  fin_cases b <;> decide

private lemma abs_binFactor_le_one (t : T) (b : Fin 2) : |binFactor t b| ≤ 1 := by
  fin_cases t <;> fin_cases b <;> decide

private lemma binFactor_bin (a b : Fin 2) :
    binFactor ⟨a.val, by omega⟩ b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma abs_Bmat_le_one {n : ℕ} (x : X n) (b : Bin n) : |Bmat n x b| ≤ 1 :=
  abs_prod_int_le_one Finset.univ (fun i => binFactor (x i) (b i))
    (fun _ _ => abs_binFactor_le_one _ _)

private lemma Bmat_line_zero {n : ℕ} (i : Fin n) (x : X n) (b : Bin n) :
    Bmat n (Function.update x i 0) b +
    Bmat n (Function.update x i 1) b +
    Bmat n (Function.update x i 2) b = 0 := by
  have hfac : ∀ c : T, Bmat n (Function.update x i c) b =
      binFactor c (b i) * ∏ j ∈ Finset.univ.erase i, binFactor (x j) (b j) := by
    intro c
    unfold Bmat
    rw [← Finset.mul_prod_erase Finset.univ (fun j => binFactor (Function.update x i c j) (b j))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfac 0, hfac 1, hfac 2, ← add_mul, ← add_mul, binFactor_line_sum, zero_mul]

private lemma Bmat_bin {n : ℕ} (a b : Bin n) :
    Bmat n (binToX a) b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, Bmat, binToX]
    exact Finset.prod_eq_one (fun i _ => by simp [binFactor_bin])
  · simp only [h, ↓reduceIte, Bmat, binToX]
    have hne : ∃ i, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [binFactor_bin, hi]

/-- Generic zero-line-sum predicate over any additive commutative monoid `R`. -/
def kerR {R : Type*} [AddCommMonoid R] {n : ℕ} (a : X n → R) : Prop :=
  ∀ i x, a (Function.update x i 0) + a (Function.update x i 1) + a (Function.update x i 2) = 0

private lemma kerR_cast_rat {n : ℕ} {a : Tab n} (ha : ker a) :
    kerR (fun x => (a x : ℚ)) := by
  intro i x
  have h := ha i x
  unfold line at h
  have hcast := congr_arg (Int.cast (R := ℚ)) h
  simpa using hcast

/-- Every zero-line vector over a commutative ring is the `Bmat`-lift of its binary entries. -/
private lemma kerR_eq_Bmat {R : Type*} [CommRing R] {n : ℕ} {a : X n → R} (ha : kerR a) :
    ∀ x : X n, a x = ∑ b : Bin n, (Bmat n x b : R) * a (binToX b) := by
  suffices h : ∀ k (x : X n), (Finset.univ.filter (fun i : Fin n => x i = 2)).card = k →
      a x = ∑ b : Bin n, (Bmat n x b : R) * a (binToX b) by
    intro x
    exact h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hno2 : ∀ i, x i ≠ 2 := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = 2) := by simp [hi]
      rw [Finset.card_eq_zero.mp hx] at hmem
      exact Finset.notMem_empty i hmem
    let b0 : Bin n := fun i => ⟨(x i).val, by
      have hlt := (x i).isLt
      have hne := hno2 i
      have hval : (x i).val ≠ 2 := fun hv => hne (Fin.ext hv)
      omega⟩
    have hxb : x = binToX b0 := by
      funext i
      exact Fin.ext rfl
    rw [hxb]
    simp [Bmat_bin]
  | succ k ih =>
    intro x hx
    have hne : (Finset.univ.filter (fun i : Fin n => x i = 2)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    have hxi : x i = 2 := (Finset.mem_filter.mp hi).2
    have hupd : Function.update x i 2 = x := Function.update_eq_self_iff.mpr hxi.symm
    have hcard : ∀ c : T, c ≠ 2 →
        (Finset.univ.filter (fun j : Fin n => Function.update x i c j = 2)).card = k := by
      intro c hc
      have heq : Finset.univ.filter (fun j : Fin n => Function.update x i c j = 2) =
          (Finset.univ.filter (fun j : Fin n => x j = 2)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji
          simp [hc]
        · simp [hji]
      rw [heq, Finset.card_erase_of_mem hi, hx]
      omega
    have h0 := ih (Function.update x i 0) (hcard 0 (by decide))
    have h1 := ih (Function.update x i 1) (hcard 1 (by decide))
    have hlin : a (Function.update x i 0) + a (Function.update x i 1) + a x = 0 := by
      have h := ha i x
      rwa [hupd] at h
    have hax : a x = -(a (Function.update x i 0) + a (Function.update x i 1)) := by
      linear_combination hlin
    rw [hax, h0, h1, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have hB : Bmat n (Function.update x i 0) b + Bmat n (Function.update x i 1) b + Bmat n x b = 0 := by
      have h := Bmat_line_zero i x b
      rwa [hupd] at h
    have hBR : (Bmat n (Function.update x i 0) b : R) + (Bmat n (Function.update x i 1) b : R) +
        (Bmat n x b : R) = 0 := by
      have hc := congr_arg (Int.cast (R := R)) hB
      simpa using hc
    linear_combination -hBR * a (binToX b)

private lemma Bmat_lift_kerR {R : Type*} [CommRing R] {n : ℕ} (y : Bin n → R) :
    kerR (fun x => ∑ b : Bin n, (Bmat n x b : R) * y b) := by
  intro i x
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  have hB : (Bmat n (Function.update x i 0) b : R) +
      (Bmat n (Function.update x i 1) b : R) +
      (Bmat n (Function.update x i 2) b : R) = 0 := by
    have hc := congr_arg (Int.cast (R := R)) (Bmat_line_zero i x b)
    simpa using hc
  linear_combination hB * y b

/-! ## Section 2: Conformal minimal-support circuits over `ℚ` -/

/-- `w` conforms in weak sign and support to `z`. -/
def conformal {n : ℕ} (w z : X n → ℚ) : Prop :=
  (∀ x, z x = 0 → w x = 0) ∧ (∀ x, 0 ≤ w x * z x)

/-- Finite support of a rational table. -/
noncomputable def supp {n : ℕ} (w : X n → ℚ) : Finset (X n) :=
  Finset.univ.filter (fun x => w x ≠ 0)

private lemma conformal_refl {n : ℕ} (z : X n → ℚ) : conformal z z :=
  ⟨fun _ h => h, fun x => mul_self_nonneg (z x)⟩

private lemma conformal_trans {n : ℕ} {u w z : X n → ℚ}
    (huw : conformal u w) (hwz : conformal w z) : conformal u z := by
  refine ⟨fun x hz => huw.1 x (hwz.1 x hz), fun x => ?_⟩
  by_cases hw : w x = 0
  · simp [huw.1 x hw]
  · have h1 := huw.2 x
    have h2 := hwz.2 x
    have hsq : 0 < w x * w x := mul_self_pos.mpr hw
    have hprod : 0 ≤ (u x * z x) * (w x * w x) := by
      have : (u x * z x) * (w x * w x) = (u x * w x) * (w x * z x) := by ring
      rw [this]
      exact mul_nonneg h1 h2
    exact nonneg_of_mul_nonneg_left hprod hsq

private lemma supp_nonempty_of_ne_zero {n : ℕ} {w : X n → ℚ} (hw : w ≠ 0) : (supp w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hw
  funext x
  by_contra hx
  have hmem : x ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [h] at hmem
  exact Finset.notMem_empty x hmem

private lemma exists_minimal_conformal {n : ℕ} {z : X n → ℚ} (hz : kerR z) (hne : z ≠ 0) :
    ∃ w : X n → ℚ, kerR w ∧ w ≠ 0 ∧ conformal w z ∧
      ∀ v : X n → ℚ, kerR v → (∀ x, w x = 0 → v x = 0) → ∃ t : ℚ, v = t • w := by
  classical
  have hex : ∃ k : ℕ, ∃ w : X n → ℚ, kerR w ∧ w ≠ 0 ∧ conformal w z ∧ (supp w).card = k :=
    ⟨(supp z).card, z, hz, hne, conformal_refl z, rfl⟩
  let k0 := Nat.find hex
  rcases Nat.find_spec hex with ⟨w, hw_ker, hw_ne, hw_conf, hw_card⟩
  refine ⟨w, hw_ker, hw_ne, hw_conf, fun v hv_ker hv_supp => ?_⟩
  by_contra hnot
  push Not at hnot
  have hsne : (supp w).Nonempty := supp_nonempty_of_ne_zero hw_ne
  let M : ℚ := (supp w).sup' hsne (fun x => v x / w x)
  rcases Finset.exists_mem_eq_sup' hsne (fun x => v x / w x) with ⟨xstar, hxstar_mem, hxstar_eq⟩
  let u : X n → ℚ := M • w - v
  have hu_ker : kerR u := by
    intro i x
    have h1 := hw_ker i x
    have h2 := hv_ker i x
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination M * h1 - h2
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hnot M
    funext x
    have hx := congr_fun hu0 x
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linarith
  have hu_conf_w : conformal u w := by
    refine ⟨fun x hwx => ?_, fun x => ?_⟩
    · simp [u, hwx, hv_supp x hwx]
    · by_cases hwx : w x = 0
      · simp [hwx]
      · have hmem : x ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩
        have hle : v x / w x ≤ M := Finset.le_sup' (fun y => v y / w y) hmem
        have hcalc : u x * w x = (M - v x / w x) * (w x * w x) := by
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hwx]
        rw [hcalc]
        exact mul_nonneg (sub_nonneg.mpr hle) (mul_self_nonneg (w x))
  have hu_conf_z : conformal u z := conformal_trans hu_conf_w hw_conf
  have hssub : supp u ⊂ supp w := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hwx
      exact hx (hu_conf_w.1 x hwx)
    · have hwxstar : w xstar ≠ 0 := (Finset.mem_filter.mp hxstar_mem).2
      have huxstar : u xstar = 0 := by
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hEq : M = v xstar / w xstar := hxstar_eq
        rw [hEq, div_mul_cancel₀ _ hwxstar, sub_self]
      have hmem : xstar ∈ supp u := heq.symm ▸ hxstar_mem
      exact (Finset.mem_filter.mp hmem).2 huxstar
  have hlt : (supp u).card < Nat.find hex := by
    rw [← hw_card]
    exact Finset.card_lt_card hssub
  exact Nat.find_min hex hlt ⟨u, hu_ker, hu_ne, hu_conf_z, rfl⟩

/-! ## Section 3: Cofactor integer circuit and Leibniz `s!` bound -/

private lemma abs_det_le_factorial {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hA : ∀ i j, |A i j| ≤ 1) : |A.det| ≤ (m.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
        refine Finset.sum_le_sum (fun σ _ => ?_)
        have hterm : |Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i| = |∏ i : Fin m, A (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hterm]
        exact abs_prod_int_le_one Finset.univ (fun i => A (σ i) i) (fun i _ => hA _ _)
    _ = (m.factorial : ℤ) := by
        simp [Fintype.card_perm, Fintype.card_fin]

private lemma det_cons_eq_sum_cofactor {m : ℕ} (r : Fin (m + 1) → ℤ)
    (R : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (Matrix.of (Fin.cons r R)).det =
      ∑ j : Fin (m + 1), r j * ((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (Fin.cons r R)).submatrix Fin.succ j.succAbove =
      R.submatrix id j.succAbove := by
    ext a b
    rfl
  rw [hsub]
  change (-1 : ℤ) ^ j.val * r j * (R.submatrix id j.succAbove).det =
    r j * ((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det)
  ring

private lemma det_cons_cofactor_rat {m : ℕ} (r : Fin (m + 1) → ℚ)
    (R : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (Matrix.of (Fin.cons r (fun i j => (R i j : ℚ)))).det =
      ∑ j : Fin (m + 1), r j *
        (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (Fin.cons r (fun i j => (R i j : ℚ)))).submatrix Fin.succ j.succAbove =
      (Int.castRingHom ℚ).mapMatrix (R.submatrix id j.succAbove) := by
    ext a b
    simp [Matrix.submatrix, Fin.cons_succ]
  rw [hsub, ← RingHom.map_det]
  change (-1 : ℚ) ^ j.val * r j * ((R.submatrix id j.succAbove).det : ℚ) =
    r j * (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ)
  push_cast
  ring

/-- Every nonzero rational zero-line vector admits a conforming nonzero integral circuit
    with every cell bounded in magnitude by `(2^n)!` and L1 norm at most `3^n * (2^n)!`. -/
private lemma exists_conformal_circuit {n : ℕ} {z : X n → ℚ} (hz : kerR z) (hne : z ≠ 0) :
    ∃ c : Tab n, ker c ∧ c ≠ 0 ∧ conformal (fun x => (c x : ℚ)) z ∧
      (∀ x, |c x| ≤ ((2 ^ n).factorial : ℤ)) ∧
      norm1 c ≤ (3 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by
  classical
  rcases exists_minimal_conformal hz hne with ⟨w0, hw0_ker, hw0_ne, hw0_conf, hw0_uniq⟩
  let s : ℕ := 2 ^ n
  have hs_pos : 0 < s := pow_pos (by decide) n
  let s' : ℕ := s - 1
  have hs_eq : s' + 1 = s := Nat.sub_add_cancel hs_pos
  have hcardB : Fintype.card (Bin n) = s' + 1 := by
    simp [Bin, s, hs_eq]
  let e : Fin (s' + 1) ≃ Bin n := (Fintype.equivFinOfCardEq hcardB).symm
  let BmatE : X n → Fin (s' + 1) → ℤ := fun x j => Bmat n x (e j)
  let rowQ : X n → (Fin (s' + 1) → ℚ) := fun x j => (BmatE x j : ℚ)
  let y0 : Fin (s' + 1) → ℚ := fun j => w0 (binToX (e j))
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    apply hw0_ne
    funext x
    rw [kerR_eq_Bmat hw0_ker x]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hj := congr_fun h0 j
    simp only [y0, Pi.zero_apply] at hj
    simp [hj]
  let Sset : Set (Fin (s' + 1) → ℚ) := {r | ∃ x : X n, w0 x = 0 ∧ r = rowQ x}
  let W : Submodule ℚ (Fin (s' + 1) → ℚ) := Submodule.span ℚ Sset
  -- Step 1: Show `finrank ℚ W = s'`.
  let evalW : (Fin (s' + 1) → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun y =>
        { toFun := fun v => ∑ j : Fin (s' + 1), v.1 j * y j
          map_add' := fun u v => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a v => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, Finset.mul_sum] }
      map_add' := fun y1 y2 => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        calc ∑ j, v.1 j * (a * y j) = ∑ j, a * (v.1 j * y j) :=
              Finset.sum_congr rfl (fun j _ => by ring)
          _ = a * ∑ j, v.1 j * y j := (Finset.mul_sum _ _ _).symm }
  have hker_evalW : LinearMap.ker evalW = Submodule.span ℚ {y0} := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hy
      let v : X n → ℚ := fun x => ∑ b : Bin n, (Bmat n x b : ℚ) * y (e.symm b)
      have hv_ker : kerR v := Bmat_lift_kerR (fun b => y (e.symm b))
      have hv_zero : ∀ x, w0 x = 0 → v x = 0 := by
        intro x hwx
        have hmem : rowQ x ∈ W := Submodule.subset_span ⟨x, hwx, rfl⟩
        have h0 := LinearMap.congr_fun hy ⟨rowQ x, hmem⟩
        simp only [evalW, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
        dsimp only [v]
        rw [← Equiv.sum_comp e]
        convert h0 using 2 with j
        simp [rowQ, BmatE]
      rcases hw0_uniq v hv_ker hv_zero with ⟨t, hvt⟩
      refine ⟨t, funext fun j => ?_⟩
      have hbin := congr_fun hvt (binToX (e j))
      simp only [v, Pi.smul_apply, smul_eq_mul] at hbin
      rw [← Equiv.sum_comp e] at hbin
      have hsum : ∑ k : Fin (s' + 1), (Bmat n (binToX (e j)) (e k) : ℚ) * y (e.symm (e k)) = y j := by
        simp [Bmat_bin]
      rw [hsum] at hbin
      simpa [y0, Pi.smul_apply, smul_eq_mul] using hbin.symm
    · rintro ⟨t, rfl⟩
      ext ⟨v, hv⟩
      simp only [evalW, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro r ⟨x, hwx, rfl⟩
        have hbx := kerR_eq_Bmat hw0_ker x
        rw [hwx, ← Equiv.sum_comp e] at hbx
        calc ∑ j, rowQ x j * (t • y0) j
            = t * ∑ j, (Bmat n x (e j) : ℚ) * w0 (binToX (e j)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp [rowQ, BmatE, y0]; ring)
          _ = t * 0 := by rw [← hbx]
          _ = 0 := mul_zero t
      · simp
      · intro u1 u2 _ _ h1 h2
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
      · intro a u _ hu
        calc ∑ j, (a • u) j * (t • y0) j
            = a * ∑ j, u j * (t • y0) j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = a * 0 := by rw [hu]
          _ = 0 := mul_zero a
  have hfinrank_ker : Module.finrank ℚ (LinearMap.ker evalW) = 1 := by
    rw [hker_evalW, finrank_span_singleton hy0_ne]
  have hfinrank_ge : s' ≤ Module.finrank ℚ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalW
    rw [Module.finrank_fin_fun, hfinrank_ker] at hrn
    have hle : Module.finrank ℚ (LinearMap.range evalW) ≤ Module.finrank ℚ (Module.Dual ℚ W) :=
      Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hle
    omega
  have hfinrank_le : Module.finrank ℚ W ≤ s' := by
    let dotY0 : (Fin (s' + 1) → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v => ∑ j, v j * y0 j
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by simp [mul_assoc, Finset.mul_sum] }
    have hWle : W ≤ LinearMap.ker dotY0 := by
      rw [Submodule.span_le]
      rintro r ⟨x, hwx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotY0, LinearMap.coe_mk, AddHom.coe_mk]
      have hbx := kerR_eq_Bmat hw0_ker x
      rw [hwx, ← Equiv.sum_comp e] at hbx
      simpa [rowQ, BmatE, y0] using hbx.symm
    have hne_dot : dotY0 ≠ 0 := by
      intro h0
      apply hy0_ne
      funext j
      have hj := LinearMap.congr_fun h0 (Pi.single j 1)
      simp only [dotY0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hj
      simpa [Pi.single_apply] using hj
    have hrange_pos : 1 ≤ Module.finrank ℚ (LinearMap.range dotY0) := by
      have hrne : LinearMap.range dotY0 ≠ ⊥ := by
        intro hbot
        apply hne_dot
        apply LinearMap.ext
        intro v
        have hv : dotY0 v ∈ LinearMap.range dotY0 := ⟨v, rfl⟩
        rw [hbot, Submodule.mem_bot] at hv
        exact hv
      exact Nat.pos_of_ne_zero (fun h0 => hrne (Submodule.finrank_eq_zero.mp h0))
    have hrn := LinearMap.finrank_range_add_finrank_ker dotY0
    rw [Module.finrank_fin_fun] at hrn
    have hle := Submodule.finrank_mono hWle
    omega
  have hfinrankW : Module.finrank ℚ W = s' := le_antisymm hfinrank_le hfinrank_ge
  -- Step 2: Pick `s'` linearly independent rows from `Sset` spanning `W`.
  rcases exists_linearIndependent ℚ Sset with ⟨I, hIsub, hIspan, hIli⟩
  have hSfin : Sset.Finite := by
    have hsub : Sset ⊆ Set.range rowQ := by
      rintro r ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    exact (Set.finite_range rowQ).subset hsub
  have hIfin : I.Finite := hSfin.subset hIsub
  have : Fintype I := hIfin.fintype
  have hIcard : Fintype.card I = s' := by
    have hIspan' : Submodule.span ℚ (Set.range (Subtype.val : I → Fin (s' + 1) → ℚ)) = W := by
      rw [Subtype.range_coe]
      exact hIspan
    have hb : Module.Basis I ℚ W :=
      (Module.Basis.span hIli).map (LinearEquiv.ofEq _ _ hIspan')
    have hcard := Module.finrank_eq_card_basis hb
    rw [hfinrankW] at hcard
    exact hcard.symm
  let eI : Fin s' ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  have hrow_ex : ∀ i : Fin s', ∃ x : X n, w0 x = 0 ∧ (eI i).1 = rowQ x := fun i =>
    hIsub (eI i).2
  choose rows hrows_zero hrows_eq using hrow_ex
  have hrows_li : LinearIndependent ℚ (fun i : Fin s' => rowQ (rows i)) := by
    have hcomp := hIli.comp eI eI.injective
    convert hcomp using 1
    funext i
    exact (hrows_eq i).symm
  have hrows_span : Submodule.span ℚ (Set.range (fun i : Fin s' => rowQ (rows i))) = W := by
    dsimp only [W]
    rw [← hIspan]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      rw [← hrows_eq i]
      exact (eI i).2
    · intro hr
      refine ⟨eI.symm ⟨r, hr⟩, ?_⟩
      rw [← hrows_eq (eI.symm ⟨r, hr⟩)]
      simp
  -- Step 3: Form the `(s') × (s'+1)` integer matrix `R` and its cofactor vector `g`.
  let R : Matrix (Fin s') (Fin (s' + 1)) ℤ := fun i j => BmatE (rows i) j
  let g : Fin (s' + 1) → ℤ := fun j => (-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det
  let c0 : Tab n := fun x => ∑ j : Fin (s' + 1), BmatE x j * g j
  have hc0_det : ∀ x : X n, c0 x = (Matrix.of (Fin.cons (BmatE x) R)).det := fun x =>
    (det_cons_eq_sum_cofactor (BmatE x) R).symm
  have hc0_ker : ker c0 := by
    have hkerR : kerR c0 := by
      have hfn : c0 = fun x => ∑ b : Bin n, (Bmat n x b : ℤ) * g (e.symm b) := by
        funext x
        dsimp only [c0, BmatE]
        rw [← Equiv.sum_comp e]
        simp
      rw [hfn]
      exact Bmat_lift_kerR (fun b => g (e.symm b))
    exact hkerR
  have hc0_bound : ∀ x : X n, |c0 x| ≤ ((2 ^ n).factorial : ℤ) := by
    intro x
    rw [hc0_det x]
    have hle := abs_det_le_factorial (Matrix.of (Fin.cons (BmatE x) R)) (fun i j => by
      refine Fin.cases ?_ ?_ i
      · change |Bmat n x (e j)| ≤ 1
        exact abs_Bmat_le_one x (e j)
      · intro a
        change |Bmat n (rows a) (e j)| ≤ 1
        exact abs_Bmat_le_one (rows a) (e j))
    simpa [s, hs_eq] using hle
  -- Show `g` is orthogonal to all rows of `R`, hence to `W`, hence `c0 x = 0` whenever `w0 x = 0`.
  have hg_orth_R : ∀ i : Fin s', ∑ j : Fin (s' + 1), (R i j : ℚ) * (g j : ℚ) = 0 := by
    intro i
    have hdet : (Matrix.of (Fin.cons (R i) R)).det = 0 := by
      refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
      ext j
      rfl
    have hsum := det_cons_eq_sum_cofactor (R i) R
    rw [hdet] at hsum
    have hc := congr_arg (Int.cast (R := ℚ)) hsum.symm
    simpa [g] using hc
  have hc0_zero : ∀ x : X n, w0 x = 0 → (c0 x : ℚ) = 0 := by
    intro x hwx
    have hmem : rowQ x ∈ Submodule.span ℚ (Set.range (fun i : Fin s' => rowQ (rows i))) := by
      rw [hrows_span]
      exact Submodule.subset_span ⟨x, hwx, rfl⟩
    have hdot : ∑ j : Fin (s' + 1), rowQ x j * (g j : ℚ) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro r ⟨i, rfl⟩
        simpa [R, rowQ] using hg_orth_R i
      · simp
      · intro u1 u2 _ _ h1 h2
        simp [add_mul, Finset.sum_add_distrib, h1, h2]
      · intro a u _ hu
        calc ∑ j, (a • u) j * (g j : ℚ)
            = a * ∑ j, u j * (g j : ℚ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = a * 0 := by rw [hu]
          _ = 0 := mul_zero a
    simpa [c0, rowQ] using hdot
  -- Show `c0 ≠ 0` by picking `v ∉ W` and taking `det (cons v R_Q) ≠ 0`.
  have hg_ne : g ≠ 0 := by
    have hWne : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℚ W = s' + 1 := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hex_v : ∃ v : Fin (s' + 1) → ℚ, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hWne
      rw [eq_top_iff]
      intro v _
      exact hall v
    rcases hex_v with ⟨v, hv⟩
    let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℚ :=
      Matrix.of (Fin.cons v (fun i j => (R i j : ℚ)))
    have hM_li : LinearIndependent ℚ (fun i => M i) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hf0 : f 0 = 0 := by
        by_contra hne0
        apply hv
        rw [← hrows_span]
        have hv_eq : v = ∑ i : Fin s', (-(f i.succ / f 0)) • rowQ (rows i) := by
          funext j
          have hfj := congr_fun hf j
          rw [Fin.sum_univ_succ] at hfj
          simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hfj ⊢
          have : f 0 * v j = -(∑ i : Fin s', f i.succ * (R i j : ℚ)) := by linarith
          calc v j = (f 0 * v j) / f 0 := by field_simp [hne0]
            _ = (-(∑ i : Fin s', f i.succ * (R i j : ℚ))) / f 0 := by rw [this]
            _ = ∑ i : Fin s', -(f i.succ / f 0) * rowQ (rows i) j := by
                rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro i _
                simp only [rowQ, R]
                ring
        rw [hv_eq]
        exact Submodule.sum_mem _ (fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      intro a
      refine Fin.cases hf0 (fun i => ?_) a
      have hf_tail : ∑ k : Fin s', f k.succ • rowQ (rows k) = 0 := by
        rw [Fin.sum_univ_succ] at hf
        rw [hf0, zero_smul, zero_add] at hf
        exact hf
      exact (Fintype.linearIndependent_iff.mp hrows_li) (fun k => f k.succ) hf_tail i
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      have hnotu : ¬ IsUnit M := by
        rw [Matrix.isUnit_iff_isUnit_det]
        simp [hdet0]
      have hrank := Matrix.linearIndependent_rows_iff_isUnit (A := M)
      exact hnotu (hrank.mp hM_li)
    have hsum_ne : ∑ j : Fin (s' + 1), v j * (g j : ℚ) ≠ 0 := by
      have h := det_cons_cofactor_rat v R
      change ∑ j : Fin (s' + 1), v j * (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ) ≠ 0
      rw [← h]
      exact hdet_ne
    intro hg0
    apply hsum_ne
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hj := congr_fun hg0 j
    simp [hj]
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    apply hg_ne
    funext j
    have hj := congr_fun h0 (binToX (e j))
    simp only [c0, BmatE, Bmat_bin, Pi.zero_apply] at hj
    simpa using hj
  -- Step 4: Scale `c0` by sign to conform to `w0` (hence to `z`).
  rcases hw0_uniq (fun x => (c0 x : ℚ)) (kerR_cast_rat hc0_ker) hc0_zero with ⟨t, ht⟩
  have ht_ne : t ≠ 0 := by
    intro ht0
    apply hc0_ne
    funext x
    have hx := congr_fun ht x
    simp only [ht0, zero_smul, Pi.zero_apply] at hx
    exact_mod_cast hx
  let c : Tab n := if 0 < t then c0 else -c0
  have hc_ker : ker c := by
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_ker
    · simp only [c, hpos, ↓reduceIte]
      intro i x
      have h := hc0_ker i x
      unfold line at h ⊢
      simp only [Pi.neg_apply]
      omega
  have hc_ne : c ≠ 0 := by
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_ne
    · simp only [c, hpos, ↓reduceIte, neg_ne_zero]
      exact hc0_ne
  have hc_conf_w0 : conformal (fun x => (c x : ℚ)) w0 := by
    have hcast : (fun x => (c x : ℚ)) = (|t| • w0) := by
      funext x
      by_cases hpos : 0 < t
      · simp only [c, hpos, ↓reduceIte, abs_of_pos hpos]
        exact congr_fun ht x
      · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht_ne
        simp only [c, hpos, ↓reduceIte, Pi.neg_apply, Int.cast_neg, abs_of_neg hneg,
          Pi.smul_apply, smul_eq_mul, neg_mul]
        have hx := congr_fun ht x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        linarith
    rw [hcast]
    refine ⟨fun x hwx => by simp [hwx], fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have : |t| * w0 x * w0 x = |t| * (w0 x * w0 x) := by ring
    rw [this]
    exact mul_nonneg (abs_nonneg t) (mul_self_nonneg (w0 x))
  have hc_bound : ∀ x, |c x| ≤ ((2 ^ n).factorial : ℤ) := by
    intro x
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_bound x
    · simpa [c, hpos, abs_neg] using hc0_bound x
  have hc_norm : norm1 c ≤ (3 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by
    unfold norm1
    have h1 : ∑ x : X n, |c x| ≤ ∑ _x : X n, ((2 ^ n).factorial : ℤ) :=
      Finset.sum_le_sum (fun x _ => hc_bound x)
    have h2 : ∑ _x : X n, ((2 ^ n).factorial : ℤ) = (3 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by
      simp [X, T, Fintype.card_pi, Fintype.card_fin]
    exact h1.trans (le_of_eq h2)
  exact ⟨c, hc_ker, hc_ne, conformal_trans hc_conf_w0 hw0_conf, hc_bound, hc_norm⟩

/-! ## Section 4: Conformal decomposition and finite-bound fiber connectivity -/

/-- Every rational zero-line vector is a sum of at most `|supp z| ≤ 3^n` positive rational
    multiples of conforming integral circuits with `norm1 ≤ 3^n * (2^n)!`. -/
private lemma conformal_decomp {n : ℕ} :
    ∀ k (z : X n → ℚ), kerR z → (supp z).card ≤ k →
      ∃ L : List (ℚ × Tab n),
        L.length ≤ k ∧
        (∀ p ∈ L, 0 < p.1 ∧ ker p.2 ∧ p.2 ≠ 0 ∧
          conformal (fun x => (p.2 x : ℚ)) z ∧
          norm1 p.2 ≤ (3 ^ n : ℤ) * ((2 ^ n).factorial : ℤ)) ∧
        ∀ x, z x = (L.map (fun p => p.1 * (p.2 x : ℚ))).sum := by
  classical
  intro k
  induction k with
  | zero =>
    intro z _ hk
    have hz0 : z = 0 := by
      funext x
      by_contra hx
      have hmem : x ∈ supp z := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hpos : 0 < (supp z).card := Finset.card_pos.mpr ⟨x, hmem⟩
      omega
    refine ⟨[], le_rfl, by simp, fun x => by simp [hz0]⟩
  | succ k ih =>
    intro z hz hk
    by_cases hz0 : z = 0
    · refine ⟨[], Nat.zero_le _, by simp, fun x => by simp [hz0]⟩
    · rcases exists_conformal_circuit hz hz0 with ⟨c, hc_ker, hc_ne, hc_conf, _, hc_norm⟩
      let cQ : X n → ℚ := fun x => (c x : ℚ)
      have hcQ_ne : cQ ≠ 0 := by
        intro h0
        apply hc_ne
        funext x
        have hx : (c x : ℚ) = 0 := congr_fun h0 x
        exact_mod_cast hx
      have hsne : (supp cQ).Nonempty := supp_nonempty_of_ne_zero hcQ_ne
      let α : ℚ := (supp cQ).inf' hsne (fun x => z x / cQ x)
      rcases Finset.exists_mem_eq_inf' hsne (fun x => z x / cQ x) with ⟨xstar, hxstar_mem, hxstar_eq⟩
      have hratio_pos : ∀ x ∈ supp cQ, 0 < z x / cQ x := by
        intro x hx
        have hcx : cQ x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hzx : z x ≠ 0 := fun h0 => hcx (hc_conf.1 x h0)
        have hmul : 0 < cQ x * z x := lt_of_le_of_ne (hc_conf.2 x) (Ne.symm (mul_ne_zero hcx hzx))
        have hdiv : z x / cQ x = (cQ x * z x) / (cQ x * cQ x) := by field_simp [hcx]
        rw [hdiv]
        exact div_pos hmul (mul_self_pos.mpr hcx)
      have hα_pos : 0 < α := by
        dsimp only [α]
        rw [hxstar_eq]
        exact hratio_pos xstar hxstar_mem
      let z' : X n → ℚ := z - α • cQ
      have hz'_ker : kerR z' := by
        intro i x
        have h1 := hz i x
        have h2 := kerR_cast_rat hc_ker i x
        simp only [z', cQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination h1 - α * h2
      have hz'_conf : conformal z' z := by
        refine ⟨fun x hzx => ?_, fun x => ?_⟩
        · have hc0 : cQ x = 0 := hc_conf.1 x hzx
          simp [z', hzx, hc0]
        · by_cases hcx : cQ x = 0
          · simp [z', hcx, mul_self_nonneg]
          · have hmem : x ∈ supp cQ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
            have hle : α ≤ z x / cQ x := Finset.inf'_le (fun y => z y / cQ y) hmem
            have hzx : z x ≠ 0 := fun h0 => hcx (hc_conf.1 x h0)
            have hmul_pos : 0 < cQ x * z x :=
              lt_of_le_of_ne (hc_conf.2 x) (Ne.symm (mul_ne_zero hcx hzx))
            have hcalc : z' x * z x = (z x / cQ x - α) * (cQ x * z x) := by
              simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hcx]
            rw [hcalc]
            exact mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hmul_pos)
      have hssub : supp z' ⊂ supp z := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro hzx
          exact hx (hz'_conf.1 x hzx)
        · have hcxstar : cQ xstar ≠ 0 := (Finset.mem_filter.mp hxstar_mem).2
          have hzxstar : z xstar ≠ 0 := fun h0 => hcxstar (hc_conf.1 xstar h0)
          have hz'xstar : z' xstar = 0 := by
            simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have hEq : α = z xstar / cQ xstar := hxstar_eq
            rw [hEq, div_mul_cancel₀ _ hcxstar, sub_self]
          have hmem : xstar ∈ supp z' :=
            heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ xstar, hzxstar⟩
          exact (Finset.mem_filter.mp hmem).2 hz'xstar
      have hcard' : (supp z').card ≤ k := by
        have hlt := Finset.card_lt_card hssub
        omega
      rcases ih z' hz'_ker hcard' with ⟨L, hLlen, hLprop, hLsum⟩
      refine ⟨(α, c) :: L, by simp; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmemL
        · exact ⟨hα_pos, hc_ker, hc_ne, hc_conf, hc_norm⟩
        · rcases hLprop p hmemL with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, conformal_trans h4 hz'_conf, h5⟩
      · intro x
        simp only [List.map_cons, List.sum_cons, ← hLsum x, z', cQ, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring

private lemma list_neg_sum {α : Type*} (L : List α) (f : α → ℚ) :
    -(L.map f).sum = (L.map (fun a => -(f a))).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]

private lemma list_abs_sum_le {α : Type*} (L : List α) (f : α → ℚ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℚ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private lemma list_sum_map_le_const {α : Type*} (L : List α) (f : α → ℚ) (C : ℚ)
    (h : ∀ a ∈ L, f a ≤ C) : (L.map f).sum ≤ (L.length : ℚ) * C := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    linarith

private lemma finset_sum_list_map_comm {ι α : Type*} (s : Finset ι) (L : List α) (f : α → ι → ℚ) :
    ∑ i ∈ s, (L.map (fun a => f a i)).sum = (L.map (fun a => ∑ i ∈ s, f a i)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Helper: in a conformal positive sum, each summand is bounded cellwise by the total. -/
private lemma conformal_term_abs_le {n : ℕ} {z : X n → ℚ} {L : List (ℚ × Tab n)}
    (hL : ∀ p ∈ L, 0 < p.1 ∧ conformal (fun x => (p.2 x : ℚ)) z)
    (hsum : ∀ x, z x = (L.map (fun p => p.1 * (p.2 x : ℚ))).sum)
    {p0 : ℚ × Tab n} (hp0 : p0 ∈ L) (hge1 : 1 ≤ p0.1) (x : X n) :
    |(p0.2 x : ℚ)| ≤ |z x| := by
  have hterm_sign : ∀ p ∈ L, 0 ≤ p.1 * (p.2 x : ℚ) * z x := by
    intro p hp
    rcases hL p hp with ⟨hα, hconf⟩
    have : p.1 * (p.2 x : ℚ) * z x = p.1 * ((p.2 x : ℚ) * z x) := by ring
    rw [this]
    exact mul_nonneg (le_of_lt hα) (hconf.2 x)
  have hsum_abs : |z x| = (L.map (fun p => |p.1 * (p.2 x : ℚ)|)).sum := by
    by_cases hzx : z x = 0
    · rw [hzx, abs_zero]
      symm
      refine List.sum_eq_zero ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      have h0 := (hL p hp).2.1 x hzx
      simp [h0]
    · by_cases hpos : 0 < z x
      · rw [abs_of_pos hpos, hsum x]
        congr 1
        refine List.map_congr_left (fun p hp => ?_)
        have hnn : 0 ≤ p.1 * (p.2 x : ℚ) :=
          nonneg_of_mul_nonneg_left (hterm_sign p hp) hpos
        exact (abs_of_nonneg hnn).symm
      · have hneg : z x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzx
        rw [abs_of_neg hneg, hsum x, list_neg_sum]
        congr 1
        refine List.map_congr_left (fun p hp => ?_)
        have hnp : p.1 * (p.2 x : ℚ) ≤ 0 :=
          nonpos_of_mul_nonneg_left (hterm_sign p hp) hneg
        exact (abs_of_nonpos hnp).symm
  have hle_sum : |p0.1 * (p0.2 x : ℚ)| ≤ (L.map (fun p => |p.1 * (p.2 x : ℚ)|)).sum :=
    List.single_le_sum (fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
      exact abs_nonneg _) _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩)
  rw [hsum_abs]
  calc |(p0.2 x : ℚ)| = 1 * |(p0.2 x : ℚ)| := (one_mul _).symm
    _ ≤ p0.1 * |(p0.2 x : ℚ)| := mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
    _ = |p0.1 * (p0.2 x : ℚ)| := by rw [abs_mul, abs_of_pos (hL p0 hp0).1]
    _ ≤ _ := hle_sum

/-- Helper: integer step along a conforming bounded vector strictly reduces `norm1`. -/
private lemma step_norm1_lt {n : ℕ} {p q c : Tab n}
    (hc_ne : c ≠ 0)
    (hconf : conformal (fun x => (c x : ℚ)) (fun x => (q x - p x : ℚ)))
    (hle : ∀ x, |c x| ≤ |q x - p x|) :
    norm1 (q - (p + c)) < norm1 (q - p) := by
  have hcell : ∀ x, |q x - (p x + c x)| = |q x - p x| - |c x| := by
    intro x
    by_cases hcz : c x = 0
    · simp [hcz]
    · have hq : 0 ≤ (c x : ℚ) * (q x - p x : ℚ) := hconf.2 x
      have hmul : 0 ≤ c x * (q x - p x) := by exact_mod_cast hq
      have hax := hle x
      by_cases hc0 : 0 ≤ c x
      · have hcp : 0 < c x := lt_of_le_of_ne hc0 (Ne.symm hcz)
        have hd0 : 0 ≤ q x - p x := nonneg_of_mul_nonneg_right hmul hcp
        rw [abs_of_nonneg hc0, abs_of_nonneg hd0] at hax ⊢
        rw [abs_of_nonneg (by omega)]
        omega
      · have hcn : c x < 0 := not_le.mp hc0
        have hdn : q x - p x ≤ 0 := nonpos_of_mul_nonneg_right hmul hcn
        rw [abs_of_neg hcn, abs_of_nonpos hdn] at hax ⊢
        rw [abs_of_nonpos (by omega)]
        omega
  have hpos_c : 0 < norm1 c := by
    unfold norm1
    have hex : ∃ x, c x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hex with ⟨x0, hx0⟩
    exact Finset.sum_pos' (fun x _ => abs_nonneg _) ⟨x0, Finset.mem_univ x0, abs_pos.mpr hx0⟩
  have hdiff : norm1 (q - (p + c)) = norm1 (q - p) - norm1 c := by
    unfold norm1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by simp only [Pi.sub_apply, Pi.add_apply]; exact hcell x)
  omega

/-- **Theorem 1 (Upper Connectivity Bound):** For every `n : ℕ`, the set of zero-line integer moves
    with L1 norm at most `9^n * (2^n)!` connects every nonnegative integer fiber. -/
theorem upper_connects (n : ℕ) :
    connects {m : Tab n | ker m ∧ norm1 m ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ)} := by
  classical
  let M : Set (Tab n) := {m : Tab n | ker m ∧ norm1 m ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ)}
  suffices h : ∀ d : ℕ, ∀ p q : Tab n, fiber p p → fiber p q →
      (norm1 (q - p)).toNat ≤ d →
      Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p q by
    intro p q hpp hpq
    exact h (norm1 (q - p)).toNat p q hpp hpq le_rfl
  intro d
  induction d with
  | zero =>
    intro p q _ _ hd
    have hnn : 0 ≤ norm1 (q - p) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h0 : norm1 (q - p) = 0 := by omega
    have heq : p = q := by
      funext x
      have hx : |q x - p x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun y _ => abs_nonneg (q y - p y))).mp h0 x (Finset.mem_univ x)
      exact (sub_eq_zero.mp (abs_eq_zero.mp hx)).symm
    subst heq
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro p q hpp hpq hd
    by_cases heq : p = q
    · subst heq
      exact Relation.ReflTransGen.refl
    · let zInt : Tab n := q - p
      have hz_ker : ker zInt := by
        intro i x
        have h1 := hpq.2 i x
        unfold line at h1 ⊢
        dsimp only [zInt, Pi.sub_apply]
        omega
      let zQ : X n → ℚ := fun x => (zInt x : ℚ)
      have hzQ_ker : kerR zQ := kerR_cast_rat hz_ker
      have hcard : (supp zQ).card ≤ 3 ^ n := by
        calc (supp zQ).card ≤ (Finset.univ : Finset (X n)).card := Finset.card_le_univ _
          _ = 3 ^ n := by simp [X, T, Fintype.card_pi, Fintype.card_fin]
      rcases conformal_decomp (3 ^ n) zQ hzQ_ker hcard with ⟨L, hLlen, hLprop, hLsum⟩
      by_cases hex : ∃ p0 ∈ L, (1 : ℚ) ≤ p0.1
      · rcases hex with ⟨⟨α0, c0⟩, hp0, hge1⟩
        rcases hLprop (α0, c0) hp0 with ⟨_, hc0_ker, hc0_ne, hc0_conf, hc0_norm⟩
        have hc0_conf' : conformal (fun x => (c0 x : ℚ)) (fun x => (q x : ℚ) - (p x : ℚ)) := by
          simpa [zQ, zInt, Pi.sub_apply] using hc0_conf
        have hle_cell : ∀ x, |c0 x| ≤ |q x - p x| := by
          intro x
          have hq := conformal_term_abs_le
            (fun r hr => ⟨(hLprop r hr).1, (hLprop r hr).2.2.2.1⟩) hLsum hp0 hge1 x
          have hq' : |(c0 x : ℚ)| ≤ |(q x - p x : ℚ)| := by simpa [zQ, zInt] using hq
          exact_mod_cast hq'
        let p' : Tab n := p + c0
        have hp'_fiber : fiber p p' := by
          refine ⟨fun x => ?_, fun i x => ?_⟩
          · have hp0x := hpp.1 x
            have hq0x := hpq.1 x
            have hax := hle_cell x
            have hmul : 0 ≤ c0 x * (q x - p x) := by
              have hq : (0 : ℚ) ≤ ((c0 x * (q x - p x) : ℤ) : ℚ) := by
                push_cast
                exact hc0_conf'.2 x
              exact_mod_cast hq
            simp only [p', Pi.add_apply]
            by_cases hc : 0 ≤ c0 x
            · omega
            · have hcn : c0 x < 0 := not_le.mp hc
              have hdn : q x - p x ≤ 0 := nonpos_of_mul_nonneg_right hmul hcn
              rw [abs_of_neg hcn, abs_of_nonpos hdn] at hax
              omega
          · have hck : line c0 i x = 0 := hc0_ker i x
            unfold line at hck ⊢
            dsimp only [p', Pi.add_apply]
            omega
        have hc0_in_M : p' - p ∈ M := by
          have hsub : p' - p = c0 := by funext x; simp [p']
          rw [hsub]
          refine ⟨hc0_ker, ?_⟩
          have h39 : (3 ^ n : ℤ) ≤ (9 ^ n : ℤ) :=
            pow_le_pow_left₀ (by decide) (by decide) n
          exact hc0_norm.trans (mul_le_mul_of_nonneg_right h39 (by positivity))
        have hstep : Relation.ReflTransGen
            (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p p' :=
          Relation.ReflTransGen.single ⟨hpp, hp'_fiber, Or.inl hc0_in_M⟩
        have hlt : norm1 (q - p') < norm1 (q - p) := step_norm1_lt hc0_ne hc0_conf' hle_cell
        have hnn : 0 ≤ norm1 (q - p) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hnn' : 0 ≤ norm1 (q - p') := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hd' : (norm1 (q - p')).toNat ≤ d := by omega
        have hp'p' : fiber p' p' := ⟨hp'_fiber.1, fun _ _ => rfl⟩
        have hp'q : fiber p' q := ⟨hpq.1, fun i x => (hpq.2 i x).trans (hp'_fiber.2 i x).symm⟩
        have htail := ih p' q hp'p' hp'q hd'
        have htail' : Relation.ReflTransGen
            (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p' q :=
          Relation.ReflTransGen.mono (fun x y hxy =>
            ⟨⟨hxy.1.1, fun i u => (hxy.1.2 i u).trans (hp'_fiber.2 i u)⟩,
             ⟨hxy.2.1.1, fun i u => (hxy.2.1.2 i u).trans (hp'_fiber.2 i u)⟩,
             hxy.2.2⟩) _ _ htail
        exact hstep.trans htail'
      · push Not at hex
        -- Every multiplier satisfies `α < 1`, so `zInt = q - p` itself has `norm1 ≤ 9^n * (2^n)!`.
        have hz_norm_rat : (norm1 zInt : ℚ) ≤ (9 ^ n : ℚ) * ((2 ^ n).factorial : ℚ) := by
          have hcell : ∀ x : X n, |(zInt x : ℚ)| ≤ (L.map (fun r => |(r.2 x : ℚ)|)).sum := by
            intro x
            calc |(zInt x : ℚ)| = |(L.map (fun r => r.1 * (r.2 x : ℚ))).sum| := by
                  rw [← hLsum x]
              _ ≤ (L.map (fun r => |r.1 * (r.2 x : ℚ)|)).sum := list_abs_sum_le L _
              _ ≤ (L.map (fun r => |(r.2 x : ℚ)|)).sum :=
                  list_sum_map_le L _ _ (fun r hr => by
                    rw [abs_mul, abs_of_pos (hLprop r hr).1]
                    exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (hex r hr)))
          have hswap : (∑ x : X n, (L.map (fun r => |(r.2 x : ℚ)|)).sum) =
              (L.map (fun r => (norm1 r.2 : ℚ))).sum := by
            rw [finset_sum_list_map_comm]
            congr 1
            refine List.map_congr_left (fun r _ => ?_)
            unfold norm1
            simp
          have hbound_list : (L.map (fun r => (norm1 r.2 : ℚ))).sum ≤
              (L.length : ℚ) * ((3 ^ n : ℚ) * ((2 ^ n).factorial : ℚ)) :=
            list_sum_map_le_const L _ _ (fun r hr => by exact_mod_cast (hLprop r hr).2.2.2.2)
          have hnorm_eq : (norm1 zInt : ℚ) = ∑ x : X n, |(zInt x : ℚ)| := by
            unfold norm1
            simp
          rw [hnorm_eq]
          have hlenQ : (L.length : ℚ) ≤ (3 : ℚ) ^ n := by exact_mod_cast hLlen
          have hstep1 : ∑ x : X n, |(zInt x : ℚ)| ≤
              (3 : ℚ) ^ n * ((3 : ℚ) ^ n * ((2 ^ n).factorial : ℚ)) :=
            (Finset.sum_le_sum (fun x _ => hcell x)).trans
              ((le_of_eq hswap).trans
                (hbound_list.trans (mul_le_mul_of_nonneg_right hlenQ (by positivity))))
          have h9 : (3 : ℚ) ^ n * ((3 : ℚ) ^ n * ((2 ^ n).factorial : ℚ)) =
              (9 : ℚ) ^ n * ((2 ^ n).factorial : ℚ) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
          exact hstep1.trans (le_of_eq h9)
        have hz_norm : norm1 zInt ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by
          exact_mod_cast hz_norm_rat
        exact Relation.ReflTransGen.single ⟨hpp, hpq, Or.inl ⟨hz_ker, hz_norm⟩⟩

/-- **Theorem 2 (Finiteness):** The connecting move set of Theorem 1 is finite. -/
theorem upper_finite (n : ℕ) :
    Set.Finite {m : Tab n | ker m ∧ norm1 m ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ)} := by
  let B : ℤ := (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ)
  have hsub : {m : Tab n | ker m ∧ norm1 m ≤ B} ⊆ Set.pi Set.univ (fun _ : X n => Set.Icc (-B) B) := by
    intro m hm x _
    have hle : |m x| ≤ norm1 m :=
      Finset.single_le_sum (f := fun y => |m y|) (fun y _ => abs_nonneg _) (Finset.mem_univ x)
    have hB : |m x| ≤ B := hle.trans hm.2
    exact abs_le.mp hB
  exact (Set.Finite.pi (fun _ => Set.finite_Icc (-B) B)).subset hsub

/-! ## Section 5: Minimum degree cap `D(n)` and exact asymptotic rate `log₂(log₂(D(k))) / k → 1` -/

lemma exists_deg_cap (n : ℕ) :
    ∃ B : ℕ, connects {m : Tab n | ker m ∧ norm1 m ≤ 2 * (B : ℤ)} := by
  refine ⟨9 ^ n * (2 ^ n).factorial, ?_⟩
  intro p q hpp hpq
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ (upper_connects n p q hpp hpq)
  have hstep : ∀ m : Tab n, ker m ∧ norm1 m ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) →
      ker m ∧ norm1 m ≤ 2 * ((9 ^ n * (2 ^ n).factorial : ℕ) : ℤ) := by
    intro m hm
    refine ⟨hm.1, ?_⟩
    have hnn : 0 ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by positivity
    have h2 : (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) ≤ 2 * ((9 ^ n * (2 ^ n).factorial : ℕ) : ℤ) := by
      push_cast; linarith
    exact hm.2.trans h2
  exact ⟨hxy.1, hxy.2.1, hxy.2.2.imp (hstep _) (hstep _)⟩

/-- `minDegCap n` is `D(n)`, the least degree cap `B` such that moves of degree `≤ B`
    (equivalently `norm1 m ≤ 2 * B`) connect every nonnegative fiber on `{0, 1, 2}^n`. -/
noncomputable def minDegCap (n : ℕ) : ℕ :=
  open Classical in Nat.find (exists_deg_cap n)

/-- **Theorem 3 (Upper Bound on `D(n)`):** `D(n) ≤ 9^n * (2^n)!` for all `n : ℕ`. -/
theorem minDegCap_le (n : ℕ) : minDegCap n ≤ 9 ^ n * (2 ^ n).factorial := by
  classical
  unfold minDegCap
  refine Nat.find_min' (exists_deg_cap n) ?_
  intro p q hpp hpq
  refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ (upper_connects n p q hpp hpq)
  have hstep : ∀ m : Tab n, ker m ∧ norm1 m ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) →
      ker m ∧ norm1 m ≤ 2 * ((9 ^ n * (2 ^ n).factorial : ℕ) : ℤ) := by
    intro m hm
    refine ⟨hm.1, ?_⟩
    have hnn : 0 ≤ (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) := by positivity
    have h2 : (9 ^ n : ℤ) * ((2 ^ n).factorial : ℤ) ≤ 2 * ((9 ^ n * (2 ^ n).factorial : ℕ) : ℤ) := by
      push_cast; linarith
    exact hm.2.trans h2
  exact ⟨hxy.1, hxy.2.1, hxy.2.2.imp (hstep _) (hstep _)⟩

/-- **Theorem 4 (Lower Bound on `D(r + 5)`):** Combining `Fiber75.growth` with `minDegCap`,
    `25 * 2^r * 8^(2^r) ≤ D(r + 5)` for all `r : ℕ`. -/
theorem minDegCap_ge (r : ℕ) : 25 * 2 ^ r * 8 ^ (2 ^ r) ≤ minDegCap (r + 5) := by
  classical
  rcases Fiber75.growth r with ⟨p, q, hforced, hlb⟩
  have hconn : connects {m : Tab (r + 5) | ker m ∧ norm1 m ≤ 2 * (minDegCap (r + 5) : ℤ)} := by
    unfold minDegCap
    exact Nat.find_spec (exists_deg_cap (r + 5))
  have hmem := hforced.2.2.2 _ hconn
  have hnorm_sym : norm1 (p - q) = norm1 (q - p) := by
    unfold norm1
    apply Finset.sum_congr rfl
    intro x _
    simp only [Pi.sub_apply]
    rw [← abs_neg, neg_sub]
  have hle : norm1 (q - p) ≤ 2 * (minDegCap (r + 5) : ℤ) := by
    rcases hmem with h | h
    · exact h.2
    · rw [← hnorm_sym]; exact h.2
  have hcomb : 2 * ((25 * 2 ^ r * 8 ^ (2 ^ r) : ℕ) : ℤ) ≤ 2 * (minDegCap (r + 5) : ℤ) := by
    have hcast : 2 * ((25 * 2 ^ r * 8 ^ (2 ^ r) : ℕ) : ℤ) = 2 * (25 * 2 ^ r * 8 ^ (2 ^ r)) := by
      push_cast; rfl
    linarith
  exact_mod_cast (show ((25 * 2 ^ r * 8 ^ (2 ^ r) : ℕ) : ℤ) ≤ (minDegCap (r + 5) : ℤ) by omega)

private lemma logb2_le_of_le_rpow {x y : ℝ} (hx : 0 < x) (h : x ≤ (2 : ℝ) ^ y) :
    Real.logb 2 x ≤ y := by
  calc Real.logb 2 x ≤ Real.logb 2 ((2 : ℝ) ^ y) :=
        Real.logb_le_logb_of_le (by norm_num) hx h
    _ = y := Real.logb_rpow (by norm_num) (by norm_num)

private lemma le_logb2_of_rpow_le {x y : ℝ} (h : (2 : ℝ) ^ y ≤ x) :
    y ≤ Real.logb 2 x := by
  have hypos : (0 : ℝ) < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) y
  calc y = Real.logb 2 ((2 : ℝ) ^ y) := (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ ≤ Real.logb 2 x := Real.logb_le_logb_of_le (by norm_num) hypos h

/-- **Theorem 5 (Exact Doubly-Exponential Rate):**
    `log₂ (log₂ (D(k))) / k → 1` as `k → ∞`. -/
theorem tendsto_log2_log2_minDegCap :
    Filter.Tendsto (fun k : ℕ => Real.logb 2 (Real.logb 2 (minDegCap k : ℝ)) / (k : ℝ))
      Filter.atTop (nhds 1) := by
  have hlower_lim : Filter.Tendsto
      (fun k : ℕ => (1 : ℝ) + Real.logb 2 (3 / 32 : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => Real.logb 2 (3 / 32 : ℝ) / (k : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  have hupper_lim : Filter.Tendsto
      (fun k : ℕ => (1 : ℝ) + Real.logb 2 ((k : ℝ) + 4) / (k : ℝ)) Filter.atTop (nhds 1) := by
    have hlog_div : Filter.Tendsto (fun x : ℝ => Real.log (x + 4) / x) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
        simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Filter.Tendsto (fun x : ℝ => Real.log (x + 4) / (x + 4)) Filter.atTop (nhds 0) :=
        h1.comp (Filter.tendsto_atTop_add_const_right (l := Filter.atTop) (4 : ℝ) Filter.tendsto_id)
      have h3 : Filter.Tendsto (fun x : ℝ => (x + 4) / x) Filter.atTop (nhds 1) := by
        have h4 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) + 4 / x) Filter.atTop (nhds 1) := by
          have hid : Filter.Tendsto (fun x : ℝ => x) Filter.atTop Filter.atTop := Filter.tendsto_id
          simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hid)
        refine h4.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [ne_of_gt hx]
      have hmul := h2.mul h3
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      have hx4 : x + 4 ≠ 0 := by linarith
      field_simp [ne_of_gt hx, hx4]
    have hnat : Filter.Tendsto (fun k : ℕ => Real.log ((k : ℝ) + 4) / (k : ℝ))
        Filter.atTop (nhds 0) :=
      hlog_div.comp tendsto_natCast_atTop_atTop
    have hlogb : Filter.Tendsto (fun k : ℕ => Real.logb 2 ((k : ℝ) + 4) / (k : ℝ))
        Filter.atTop (nhds 0) := by
      have hmul := hnat.div_const (Real.log 2)
      rw [zero_div] at hmul
      refine hmul.congr (fun k => ?_)
      simp [Real.logb, div_div, mul_comm]
    simpa using tendsto_const_nhds.add hlogb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 5] with k hk
    let r := k - 5
    have hkr : r + 5 = k := Nat.sub_add_cancel hk
    have hD_ge : 25 * 2 ^ r * 8 ^ (2 ^ r) ≤ minDegCap k := by
      rw [← hkr]
      exact minDegCap_ge r
    have hD_ge_pow : 2 ^ (3 * 2 ^ r) ≤ minDegCap k := by
      have h8 : 8 ^ (2 ^ r) = 2 ^ (3 * 2 ^ r) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      calc 2 ^ (3 * 2 ^ r) = 1 * 8 ^ (2 ^ r) := by rw [one_mul, h8]
        _ ≤ (25 * 2 ^ r) * 8 ^ (2 ^ r) :=
            Nat.mul_le_mul_right _ (Nat.mul_pos (by decide) (pow_pos (by decide) r))
        _ ≤ minDegCap k := hD_ge
    have hD_ge_rpow : (2 : ℝ) ^ ((3 / 32 : ℝ) * (2 : ℝ) ^ k) ≤ (minDegCap k : ℝ) := by
      have hexp : (3 / 32 : ℝ) * (2 : ℝ) ^ k = ((3 * 2 ^ r : ℕ) : ℝ) := by
        rw [← hkr, pow_add]
        push_cast
        ring
      rw [hexp, Real.rpow_natCast]
      exact_mod_cast hD_ge_pow
    have hlog1 : (3 / 32 : ℝ) * (2 : ℝ) ^ k ≤ Real.logb 2 (minDegCap k : ℝ) :=
      le_logb2_of_rpow_le hD_ge_rpow
    have hlog2 : (k : ℝ) + Real.logb 2 (3 / 32 : ℝ) ≤
        Real.logb 2 (Real.logb 2 (minDegCap k : ℝ)) := by
      have hpos : (0 : ℝ) < (3 / 32 : ℝ) * (2 : ℝ) ^ k := by positivity
      calc (k : ℝ) + Real.logb 2 (3 / 32 : ℝ)
          = Real.logb 2 (3 / 32 : ℝ) + Real.logb 2 ((2 : ℝ) ^ k) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
        _ = Real.logb 2 ((3 / 32 : ℝ) * (2 : ℝ) ^ k) :=
            (Real.logb_mul (by norm_num) (by positivity)).symm
        _ ≤ Real.logb 2 (Real.logb 2 (minDegCap k : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) hpos hlog1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiv := div_le_div_of_nonneg_right hlog2 (le_of_lt hkpos)
    rw [add_div, div_self (ne_of_gt hkpos)] at hdiv
    exact hdiv
  · filter_upwards [Filter.eventually_ge_atTop 5] with k hk
    have hD_le : minDegCap k ≤ 9 ^ k * (2 ^ k).factorial := minDegCap_le k
    have hfact_le : (2 ^ k).factorial ≤ (2 ^ k) ^ (2 ^ k) := Nat.factorial_le_pow (2 ^ k)
    have h9_le : 9 ^ k ≤ 2 ^ (4 * k) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by decide) k
    have hD_le_pow : minDegCap k ≤ 2 ^ ((k + 4) * 2 ^ k) := by
      calc minDegCap k ≤ 9 ^ k * (2 ^ k).factorial := hD_le
        _ ≤ 2 ^ (4 * k) * (2 ^ k) ^ (2 ^ k) := Nat.mul_le_mul h9_le hfact_le
        _ = 2 ^ (4 * k + k * 2 ^ k) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ ((k + 4) * 2 ^ k) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            have hk2 : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
            have h4 : 4 * k ≤ 4 * 2 ^ k := Nat.mul_le_mul_left 4 hk2
            linarith [show (k + 4) * 2 ^ k = k * 2 ^ k + 4 * 2 ^ k by ring]
    have hD_pos : (0 : ℝ) < (minDegCap k : ℝ) := by
      let r := k - 5
      have hkr : r + 5 = k := Nat.sub_add_cancel hk
      have hge := minDegCap_ge r
      rw [hkr] at hge
      have hpos : 0 < minDegCap k := lt_of_lt_of_le (by positivity) hge
      exact_mod_cast hpos
    have hD_le_rpow : (minDegCap k : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 4) * (2 : ℝ) ^ k) := by
      have hexp : (((k + 4) * 2 ^ k : ℕ) : ℝ) = ((k : ℝ) + 4) * (2 : ℝ) ^ k := by push_cast; ring
      rw [← hexp, Real.rpow_natCast]
      exact_mod_cast hD_le_pow
    have hlog1 : Real.logb 2 (minDegCap k : ℝ) ≤ ((k : ℝ) + 4) * (2 : ℝ) ^ k :=
      logb2_le_of_le_rpow hD_pos hD_le_rpow
    have hlog1_pos : (0 : ℝ) < Real.logb 2 (minDegCap k : ℝ) := by
      let r := k - 5
      have hkr : r + 5 = k := Nat.sub_add_cancel hk
      have hge := minDegCap_ge r
      rw [hkr] at hge
      have h2 : (2 : ℝ) ≤ (minDegCap k : ℝ) := by
        have h2n : 2 ≤ minDegCap k := le_trans (by
          have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
          have : 1 ≤ 8 ^ (2 ^ r) := Nat.one_le_pow _ _ (by decide)
          nlinarith) hge
        exact_mod_cast h2n
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (minDegCap k : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    have hlog2 : Real.logb 2 (Real.logb 2 (minDegCap k : ℝ)) ≤
        (k : ℝ) + Real.logb 2 ((k : ℝ) + 4) := by
      calc Real.logb 2 (Real.logb 2 (minDegCap k : ℝ))
          ≤ Real.logb 2 (((k : ℝ) + 4) * (2 : ℝ) ^ k) :=
            Real.logb_le_logb_of_le (by norm_num) hlog1_pos hlog1
        _ = Real.logb 2 ((k : ℝ) + 4) + Real.logb 2 ((2 : ℝ) ^ k) :=
            Real.logb_mul (by positivity) (by positivity)
        _ = (k : ℝ) + Real.logb 2 ((k : ℝ) + 4) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, add_comm]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hdiv := div_le_div_of_nonneg_right hlog2 (le_of_lt hkpos)
    rw [add_div, div_self (ne_of_gt hkpos)] at hdiv
    exact hdiv

#print axioms abs_prod_int_le_one
#print axioms binFactor_line_sum
#print axioms abs_binFactor_le_one
#print axioms binFactor_bin
#print axioms abs_Bmat_le_one
#print axioms Bmat_line_zero
#print axioms Bmat_bin
#print axioms kerR_cast_rat
#print axioms kerR_eq_Bmat
#print axioms Bmat_lift_kerR
#print axioms conformal_refl
#print axioms conformal_trans
#print axioms supp_nonempty_of_ne_zero
#print axioms exists_minimal_conformal
#print axioms abs_det_le_factorial
#print axioms det_cons_eq_sum_cofactor
#print axioms det_cons_cofactor_rat
#print axioms exists_conformal_circuit
#print axioms conformal_decomp
#print axioms list_neg_sum
#print axioms list_abs_sum_le
#print axioms list_sum_map_le
#print axioms list_sum_map_le_const
#print axioms finset_sum_list_map_comm
#print axioms conformal_term_abs_le
#print axioms step_norm1_lt
#print axioms upper_connects
#print axioms upper_finite
#print axioms exists_deg_cap
#print axioms minDegCap_le
#print axioms minDegCap_ge
#print axioms logb2_le_of_le_rpow
#print axioms le_logb2_of_rpow_le
#print axioms tendsto_log2_log2_minDegCap

/- Vendored from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/
#print axioms Bin
#print axioms binToX
#print axioms binFactor
#print axioms Bmat
#print axioms kerR
#print axioms conformal
#print axioms supp
#print axioms minDegCap

end Fiber75
