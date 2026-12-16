import GammaSchedules
/- An independent transfer lemma. No changes to the original 50 files.
   The 7-bit input is discharged separately in SevenResults. -/
namespace Gamma.Dense.SevenBounds
open Filter Real
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096
variable (s : Seed 7 5 4251286)
include s

theorem middle : Seed 17 9 (4251286^1152) := by
  have t := step 7 2 1 2 _ (by decide) (by decide) (by decide) (by decide) s
  rw [show count 7 2 2 1 = 1152 by decide] at t
  exact t

theorem rate363 : 1 / 99 ≤ adjustedRate 363 := by
  let e := 1152 * count 17 5 21 1
  have t := step 17 5 1 21 _ (by decide) (by decide) (by decide) (by decide)
    ((middle s).shrink (by decide))
  rw [← pow_mul] at t
  have seed : Seed 363 (face 363) (4251286^e) := t.shrink (by decide)
  have bd : (363+10)*2^363 ≤ (e*22)*99 := by decide +kernel
  have h : (2:ℝ)^(e*22) ≤ ((4251286^e : ℕ) : ℝ) := by
    rw [mul_comm e, pow_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine le_trans ?_ (seed.le_adjustedRate (by decide))
  apply le_trans _ (div_le_div_of_nonneg_right
    (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h) (by positivity))
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast bd

theorem lower : 1/99 ≤ protectedConstant :=
  (rate363 s).trans (adjustedRate_le_constant (by decide))

theorem asymptotic : 1/198 ≤ liminf (fun k : ℕ =>
    logb 2 (Fiber75.minDegCap k) / ((k : ℝ) * 2^k)) atTop := by
  have h := (rate_liminfs (s := face) protectedRate_tendsto).2.2
  exact le_trans (by linarith [lower s]) h

#print axioms lower
#print axioms asymptotic
end Gamma.Dense.SevenBounds
