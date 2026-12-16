import QSpec
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
/- Spectral AM-GM adapted from SmithMarkovBounds. No metric preconditioning. -/
namespace GammaQ
open Matrix Filter Asymptotics Real
variable {b n : ℕ}

theorem degree_bound (b n : ℕ) [NeZero b] (hn : 0 < n) :
    minDegCap (b+1) n ≤ b^n * (b+1)^n * Delta b n / 2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (reference ..).mpr (finite_cap b k)

private theorem det_le_trace_mean {d : ℕ} (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hp : M.PosSemidef) (ht : M.trace ≤ (d : ℝ) * d) : M.det ≤ (d : ℝ)^d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let z := hp.isHermitian.eigenvalues
  have hz (i) : 0 ≤ z i := hp.eigenvalues_nonneg i
  have hs : ∑ i, z i ≤ (d : ℝ) * d := by
    rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [z] using ht
  have he : M.det = ∏ i, z i := by simpa [z] using hp.isHermitian.det_eq_prod_eigenvalues
  have hm := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by intros; norm_num) (by simpa using hd') (fun i _ => hz i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hm
  replace hm := hm.trans ((div_le_iff₀ hd').mpr hs)
  have hx := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (fun i _ => hz i)) _) hm d
  rw [← Real.rpow_mul_natCast (Finset.prod_nonneg (fun i _ => hz i)),
    inv_mul_cancel₀ hd'.ne', Real.rpow_one] at hx
  rwa [he]

lemma minor_squared [NeZero b] {d : ℕ} (e : Fin d ≃ Cell b n) (x : Fin d → X b n) :
    (Matrix.of fun i j => Bmat n (x i) (e j)).det.natAbs ^ 2 ≤ d^d := by
  let A := Matrix.of fun i j => Bmat n (x i) (e j)
  let M : Matrix (Fin d) (Fin d) ℝ := A.map (fun v => (v : ℝ))
  have hd : d = b^n := by simpa [Cell] using Fintype.card_congr e
  have sqM (i j) : M i j * M i j ≤ 1 := by
    simp only [M,A,Matrix.map_apply,of_apply,Bmat,Int.cast_prod,← Finset.prod_mul_distrib]
    apply Finset.prod_le_one₀ (fun _ _ => mul_self_nonneg _)
    intro k _
    unfold factor
    split_ifs <;> norm_num
  have ht : (M * Mᴴ).trace ≤ (d : ℝ) * d := by
    rw [Matrix.trace]
    calc
      _ ≤ ∑ _ : Fin d, ∑ _ : Fin d, (1:ℝ) := by
        simp only [Matrix.diag_apply,mul_apply,conjTranspose_apply,star_trivial]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sqM i j
      _ = _ := by simp
  have h := det_le_trace_mean (by rw [hd]; exact pow_pos (NeZero.pos _) _) (posSemidef_self_mul_conjTranspose M) ht
  have hM : M.det = (A.det : ℝ) := (Int.cast_det _).symm
  rw [det_mul,det_conjTranspose,star_trivial,hM,← sq] at h
  have hn : (A.det.natAbs : ℝ)^2 ≤ (d:ℝ)^d := by simpa [sq_abs] using h
  exact_mod_cast hn

theorem hadamard_sq (b n : ℕ) [NeZero b] : Delta b n ^ 2 ≤ (b^n)^(b^n) := by
  rw [← Nat.le_sqrt']
  exact Finset.sup_le fun p _ => Nat.le_sqrt'.mpr (minor_squared p.1 p.2)

theorem hadamard (b n : ℕ) [NeZero b] :
    (Delta b n : ℝ) ≤ ((b:ℝ)^n) ^ (((b:ℝ)^n) / 2 : ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),← Nat.cast_pow (α := ℝ) b n, Real.rpow_natCast]
  exact_mod_cast hadamard_sq b n

lemma logNat_nonneg (n : ℕ) : 0 ≤ logb 2 n := by
  by_cases h : n = 0
  · simp [h]
  exact logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem log_upper (b n : ℕ) [NeZero b] (hn : 0 < n) :
    logb 2 (minDegCap (b+1) n) ≤ (2 * logb 2 b + logb 2 (↑(b+1 : ℕ))) * (n * (b:ℝ)^n) := by
  have l := logNat_nonneg b
  have k := logNat_nonneg (b+1)
  by_cases h : minDegCap (b+1) n = 0
  · rw [h,Nat.cast_zero,logb_zero]; positivity
  have bd := (degree_bound b n hn).trans (Nat.div_le_self _ _)
  have dp : 0 < Delta b n := Nat.pos_of_ne_zero fun eq => h (by simpa [eq] using bd)
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have ld := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) (hadamard b n)
  rw [logb_rpow_eq_mul_logb_of_pos (by positivity),logb_pow] at ld
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (show (0:ℝ) < minDegCap (b+1) n by positivity)
    (show (minDegCap (b+1) n : ℝ) ≤ (b:ℝ)^n * (↑(b+1 : ℕ) : ℝ)^n * Delta b n by exact_mod_cast bd)
  rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
    logb_pow,logb_pow] at L
  have H := le_mul_of_one_le_right
    (show 0 ≤ (n:ℝ) * logb 2 b + n * logb 2 (↑(b+1 : ℕ)) by positivity) (one_le_pow₀ hb (n := n))
  linarith only [L,ld,H,show 0 ≤ (b:ℝ)^n * (n * logb 2 b) by positivity]

theorem upper_order (b : ℕ) [NeZero b] :
    (fun n : ℕ => logb 2 (minDegCap (b+1) n)) =O[atTop] (fun n => (n:ℝ) * (b:ℝ)^n) := by
  refine isBigO_iff.mpr ⟨2 * logb 2 b + logb 2 (↑(b+1 : ℕ)),?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logNat_nonneg _),abs_of_nonneg (by positivity)]
  exact log_upper b n hn

#print axioms degree_bound
#print axioms hadamard
#print axioms upper_order
end GammaQ
