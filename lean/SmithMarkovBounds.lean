import CircuitTransfer
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace SmithMarkov
open Fiber75 Matrix CircuitTransfer
open scoped Kronecker
noncomputable section

/-- All integral zero-line tables, in FiberCert's coordinates. -/
def lattice (k : ℕ) : Submodule ℤ (Tab k) where
  carrier := {a | ker a}
  zero_mem' := by intro i x; simp [line]
  add_mem' := by
    intro a b ha hb i x
    have e := ha i x
    have f := hb i x
    simp only [line, Pi.add_apply] at *
    omega
  smul_mem' := by
    intro r a ha i x
    have e := ha i x
    simp only [line, Pi.smul_apply, smul_eq_mul, ← mul_add] at *
    rw [e, mul_zero]

def parameterization (k : ℕ) : (Bin k → ℤ) ≃ₗ[ℤ] lattice k where
  toFun y := ⟨fun x => ∑ b, Bmat k x b * y b, Bmat_lift_kerR y⟩
  invFun a b := a.val (binToX b)
  left_inv y := by funext b; simp [Bmat_bin]
  right_inv a := by
    apply Subtype.ext
    funext x
    exact (kerR_eq_Bmat (R := ℤ) (a := a.val) a.property x).symm
  map_add' y z := by
    apply Subtype.ext
    funext x
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r y := by
    apply Subtype.ext
    funext x
    simp [Finset.mul_sum, mul_left_comm]

theorem lattice_rank (k : ℕ) : Module.finrank ℤ (lattice k) = 2 ^ k := by
  rw [← (parameterization k).finrank_eq, Module.finrank_pi]
  simp [Bin]

theorem column_norm {k : ℕ} (b : Bin k) :
    norm1 (fun x => Bmat k x b) = 2 ^ k := by
  have h (u : Fin 2) : ∑ t : T, |binFactor t u| = 2 := by fin_cases u <;> decide
  unfold norm1 Bmat
  simp_rw [Finset.abs_prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => T) (fun i t => |binFactor t (b i)|)]
  simp [h]

/-- Metric in binary coordinates. -/
def localQ : Matrix (Fin 2) (Fin 2) ℝ := !![2,-1; -1,2]

def metric (k : ℕ) : Matrix (Bin k) (Bin k) ℝ :=
  Matrix.of fun a b => ∏ i, localQ (a i) (b i)

theorem metric_det (k : ℕ) : (metric k).det = 3 ^ (k * 2^k / 2) := by
  induction k with
  | zero =>
    rw [det_unique]
    simp [metric]
  | succ k ih =>
    let e : Fin 2 × Bin k ≃ Bin (k+1) := Fin.consEquiv (fun _ => Fin 2)
    have h : (metric (k+1)).submatrix e e = localQ ⊗ₖ metric k := by
      ext a b
      simp [metric, e, Fin.prod_univ_succ, kroneckerMap_apply]
    have hq : localQ.det = 3 := by norm_num [localQ, det_fin_two]
    rw [← det_submatrix_equiv_self e, h, det_kronecker, hq, ih, Fintype.card_fin,
      show Fintype.card (Bin k) = 2^k by simp [Bin], ← pow_mul, ← pow_add]
    congr 1
    have ev : 2 ∣ k * 2^k := by
      cases k with
      | zero => simp
      | succ n => rw [pow_succ, ← mul_assoc]; exact dvd_mul_left _ _
    rw [Nat.div_mul_cancel ev, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ring

private def diff : Matrix (Fin 2) (Fin 3) ℝ := !![1, -1, 0; 0, 1, -1]

theorem metric_psd (k : ℕ) : (metric k).PosSemidef := by
  let U : Matrix (Bin k) (X k) ℝ := Matrix.of fun a x => ∏ i, diff (a i) (x i)
  have gram (a b : Fin 2) : localQ a b = ∑ t, diff a t * diff b t := by
    fin_cases a <;> fin_cases b <;> norm_num [localQ, diff, Fin.sum_univ_succ]
  have h : metric k = U * Uᴴ := by
    ext a b
    simp only [metric, of_apply, gram, Fintype.prod_sum, mul_apply, U, conjTranspose_apply,
      star_trivial, Finset.prod_mul_distrib]
  rw [h]
  exact posSemidef_self_mul_conjTranspose _

private def f (t : T) (u : Fin 2) : ℝ := binFactor t u

theorem row_energy {k : ℕ} (x : X k) :
    (∑ b : Bin k, (∑ a : Bin k, (Bmat k x a : ℝ) * metric k a b) * (Bmat k x b : ℝ))
      = 2 ^ k := by
  have h (t : T) : (∑ v, (∑ u, f t u * localQ u v) * f t v) = 2 := by
    fin_cases t <;> norm_num [f, binFactor, localQ, Fin.sum_univ_succ]
  have hx (a : Bin k) : (Bmat k x a : ℝ) = ∏ i, f (x i) (a i) := by
    simp [Bmat, f]
  have inner (b : Bin k) :
      (∑ a : Bin k, (Bmat k x a : ℝ) * metric k a b) =
      ∏ i, ∑ u, f (x i) u * localQ u (b i) := by
    simp only [hx, metric, of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  simp_rw [inner, hx, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 2)
    (fun i v => (∑ u, f (x i) u * localQ u v) * f (x i) v)]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem det_le_trace_mean {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hp : M.PosSemidef) (ht : M.trace = (d : ℝ) * d) : M.det ≤ (d : ℝ)^d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let z := hp.isHermitian.eigenvalues
  have hz (i) : 0 ≤ z i := hp.eigenvalues_nonneg i
  have hs : ∑ i, z i = (d : ℝ) * d := by
    rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [z] using ht
  have he : M.det = ∏ i, z i := by simpa [z] using hp.isHermitian.det_eq_prod_eigenvalues
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by intros; norm_num) (by simpa using hd') (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, hs, mul_div_cancel_right₀ _ hd'.ne'] at hm
  have hx := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hz i)) _) hm d
  rw [← Real.rpow_mul_natCast (Finset.prod_nonneg (fun i _ => hz i)),
    inv_mul_cancel₀ hd'.ne', Real.rpow_one] at hx
  rwa [he]

/-- Squared form of the preconditioned Hadamard bound, with no numerical roots. -/
theorem minor_squared {k d : ℕ} (e : Fin d ≃ Bin k) (x : Fin d → X k) :
    (Matrix.of fun i j => Bmat k (x i) (e j)).det.natAbs ^ 2 * 3^(k * 2^k / 2)
      ≤ (2^k)^(2^k) := by
  let A := Matrix.of fun i j => Bmat k (x i) (e j)
  let M : Matrix (Fin d) (Fin d) ℝ := A.map (fun v => (v : ℝ))
  let Q := (metric k).submatrix e e
  have hd : d = 2^k := by simpa [Bin] using Fintype.card_congr e
  have ht : (M * Q * Mᴴ).trace = (d : ℝ) * d := by
    have diagE (i : Fin d) : (M * Q * Mᴴ) i i = (d : ℝ) := by
      have h := row_energy (x i)
      rw [← Equiv.sum_comp e] at h
      simp_rw [← Equiv.sum_comp e (fun a => (Bmat k (x i) a : ℝ) * metric k a _)] at h
      simp only [mul_apply, conjTranspose_apply, star_trivial, M, A, map_apply, of_apply, Q,
        submatrix_apply]
      exact h.trans (by rw [hd]; push_cast; rfl)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, diagE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp := ((metric_psd k).submatrix e).mul_mul_conjTranspose_same M
  have h := det_le_trace_mean (by rw [hd]; positivity) hp ht
  have hM : M.det = (A.det : ℝ) := (Int.cast_det _).symm
  have hQ : Q.det = 3 ^ (k * 2^k / 2) := (det_submatrix_equiv_self e _).trans (metric_det k)
  rw [det_mul, det_mul, det_conjTranspose, star_trivial, hQ, hM,
      mul_right_comm, ← sq] at h
  have hr : (A.det : ℝ)^2 * 3^(k * 2^k / 2) ≤ ((2^k : ℕ) : ℝ)^(2^k) := by
    conv_rhs => rw [← hd]
    exact h
  have hn : ((A.det.natAbs : ℝ)^2 * 3^(k * 2^k / 2)) ≤ ((2^k : ℕ) : ℝ)^(2^k) := by
    simpa [sq_abs] using hr
  exact_mod_cast hn

def cap (k : ℕ) : ℕ := Nat.sqrt ((2^k)^(2^k) / 3^(k * 2^k / 2))

theorem minor_cap (k : ℕ) : MinorCap k (cap k) := by
  intro d e x
  have h := minor_squared e x
  rw [sq, ← Nat.le_div_iff_mul_le (by positivity), ← Nat.le_sqrt] at h
  rw [← Int.natCast_natAbs]
  exact_mod_cast h

/-- Positive mass in Spec79, including feasibility at every prefix of the path. -/
theorem degree_bound (D : ℕ → ℕ) (hD : Spec79.Reference D) (n : ℕ) :
    2 * D (n+1) ≤ 2^(n+1) * ((3^(n+1) - (2^(n+1) - 1)) * cap (n+1)) := by
  suffices h : D (n+1) ≤ 2^(n+1) * ((3^(n+1) - (2^(n+1) - 1)) * cap (n+1)) / 2 by omega
  apply (hD n _).mpr
  apply Bridge79.collect (connects_of_minorCap (minor_cap (n+1)))
  rintro m ⟨hk,h⟩
  rw [Bridge79.norm_degree _ ((Bridge79.margin_iff _).mpr hk)] at h
  have H : 2 * Spec79.degree m ≤ 2^(n+1) * ((3^(n+1) - (2^(n+1) - 1)) * cap (n+1)) := by exact_mod_cast h
  exact ⟨hk, by omega⟩

theorem cap_strict (n : ℕ) : cap (n+1) < (2^(n+1)).factorial := by
  by_cases hn : n = 0
  · subst n; decide
  let m := 2^n
  have hm : 0 < m := by unfold m; positivity
  have he : 2^(n+1) = m * 2 := pow_succ _ _
  have hf : m^m ≤ (m*2).factorial := by
    rw [mul_two]
    have h := @Nat.factorial_mul_pow_le_factorial m m
    exact le_trans (Nat.pow_le_pow_left (Nat.le_succ m) m)
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)) h)
  have hg : 2^(m*2) < 3^((n+1)*(m*2)/2) := by
    rw [← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2), mul_comm m 2,
      pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (lt_of_lt_of_le (by decide : 2^2 < 3^2)
      (Nat.pow_le_pow_right (by decide) (by omega))) hm.ne'
  unfold cap
  rw [he, Nat.sqrt_lt', Nat.div_lt_iff_lt_mul (by positivity), mul_pow, pow_mul m]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hf 2) hg (by positivity)

/-- The gcd of all table entries is precisely the cofactor content.
    No independence hypothesis is needed, even for zero content. -/
theorem cofactor_content {k r : ℕ} (e : Fin (r+1) ≃ Bin k)
    (R : Matrix (Fin r) (Fin (r+1)) ℤ) (d : ℤ) :
    (∀ x : X k, d ∣ (Matrix.of (Fin.cons (fun j => Bmat k x (e j)) R)).det) ↔
    ∀ j : Fin (r+1), d ∣ (R.submatrix id j.succAbove).det := by
  constructor
  · intro h j
    have H := h (binToX (e j))
    rw [det_cons_eq_sum_cofactor] at H
    simp only [Bmat_bin, Equiv.apply_eq_iff_eq, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at H
    rcases Int.units_eq_one_or ((-1 : ℤˣ)^j.val) with ht | ht
    · have h' : (-1 : ℤ)^j.val = 1 := by simpa using congrArg Units.val ht
      simpa [h'] using H
    · have h' : (-1 : ℤ)^j.val = -1 := by simpa using congrArg Units.val ht
      simpa [h'] using H
  · intro h x
    rw [det_cons_eq_sum_cofactor]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (h j) _) _

#print axioms lattice
#print axioms parameterization
#print axioms lattice_rank
#print axioms column_norm
#print axioms localQ
#print axioms metric
#print axioms metric_det
#print axioms diff
#print axioms metric_psd
#print axioms f
#print axioms row_energy
#print axioms det_le_trace_mean
#print axioms minor_squared
#print axioms cap
#print axioms minor_cap
#print axioms degree_bound
#print axioms cap_strict
#print axioms cofactor_content

end
end SmithMarkov
