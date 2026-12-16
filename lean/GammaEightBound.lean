import GammaSharper
import GammaEight

/- Same dimension choices and exponent bounds as GammaSharper, now with
   the 8-gain four-axis seed. The two numerical lemmas are reused. -/
namespace ExternalEight
set_option exponentiation.threshold 4096
open Gamma.Dense Real

open private ExternalSharper.small_numeric from GammaSharper in
private lemma small_seed (k : ℕ) (hk : 32 ≤ k) (hu : k ≤ 52) :
    ∃ e : ℕ, Seed k (face k) (8 ^ e) ∧ (k+10)*2^k ≤ 5300*e := by
  let n := if k ≤ 36 then 4 else if k ≤ 43 then 5 else 6
  let d := k-1-n*7
  have hn : 0 < n := by unfold n; split_ifs <;> omega
  have hd : 0 < d := by unfold d n; split_ifs <;> omega
  have dim : k = 1+d+n*7 := by unfold d n; split_ifs <;> omega
  have hf : face k ≤ 1+n*(1+2) := by unfold face n; split_ifs <;> omega
  have small := Gamma.Dense.Eight.padded 7 4 (by decide) (by decide)
  have main := (step 7 1 d n 8 (by decide) hd hn (by decide) small).shrink hf
  rw [← dim] at main
  refine ⟨_, main, ExternalSharper.small_numeric k n d dim hn ?_⟩
  unfold n
  split_ifs <;> norm_num <;> omega

private lemma special_seed :
    ∃ e : ℕ, Seed 68 (face 68) (8 ^ e) ∧ (68+10)*2^68 ≤ 5300*e := by
  have A := Gamma.Dense.Eight.padded 8 5 (by decide) (by decide)
  have B := step 8 2 1 2 8 (by decide) (by decide) (by decide) (by decide) A
  have C : Seed 19 (5+3) (8 ^ count 8 2 2 1) := B.shrink (by decide)
  have M := (step 19 5 6 3 _ (by decide) (by decide) (by decide) (by decide) C).shrink
    (show face 68 ≤ 1+3*(5+2) by decide)
  rw [← pow_mul] at M
  exact ⟨_, M, by decide +kernel⟩

open private ExternalSharper.base_numeric from GammaSharper in
theorem eight_seed (k : ℕ) (hk : 32 ≤ k) :
    ∃ e : ℕ, Seed k (face k) (8 ^ e) ∧ (k+10)*2^k ≤ 5300*e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 1024 ≤ k
    · obtain ⟨hj,lt,up⟩ := root _ h
      obtain ⟨hr,hn,hd,hj',dim,hf,ineq⟩ := params k k.sqrt hj (Nat.sqrt_le k) up
      obtain ⟨e, seed, bound⟩ := ih _ lt hj
      have main := (step _ _ _ _ _ hr hd hn hj' seed).shrink hf
      rw [← dim,← pow_mul] at main
      exact ⟨_, main, ineq.trans ((Nat.mul_le_mul_right _ bound).trans_eq (Nat.mul_assoc ..))⟩
    by_cases hsmall : k ≤ 52
    · exact small_seed k hk hsmall
    by_cases h68 : k = 68
    · subst k
      exact special_seed
    let n := (k-5)/16
    let d := k-4-n*16
    have hn : 3 ≤ n := by unfold n; omega
    have hu : n ≤ 63 := by unfold n; omega
    have hd : 0 < d := by unfold d n; omega
    have dim : k = 4+d+n*16 := by unfold d n; omega
    have hf : face k ≤ 1+n*(4+2) := by unfold face n; omega
    have hs : k+10 ≤ 26*n := by unfold n; omega
    have A := Gamma.Dense.Eight.padded 7 4 (by decide) (by decide)
    have small : Seed 16 7 (8 ^ 448) :=
      step 7 1 1 2 8 (by decide) (by decide) (by decide) (by decide) A
    have main := (step 16 4 d n _ (by decide) hd (by omega) (by decide) small).shrink hf
    rw [← dim,← pow_mul] at main
    exact ⟨_, main, ExternalSharper.base_numeric k n d dim hn hu hs⟩

theorem eight_lower (D : ℕ → ℕ) (hD : Spec79.Reference D) (m : ℕ) (hm : 33 ≤ m) :
    3 * (m : ℝ) * 2^m / 10600 ≤ logb 2 (D m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨e,seed,bound⟩ := eight_seed k (by omega)
  have low : 2 ^ (3*e) ≤ D (k+1) := by
    rw [pow_mul]
    exact le_trans (Nat.pow_le_pow_left (by decide) _) (seed.force (by omega) D hD)
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ) ^ (3*e) ≤ D (k+1) by exact_mod_cast low)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  apply le_trans _ L
  apply (div_le_iff₀ (by positivity)).mpr
  have t : 3*(k+1)*2^(k+1) ≤ (3*e)*10600 := by
    calc
      _ = 6 * ((k+1)*2^k) := by rw [pow_succ]; ring
      _ ≤ 6 * (5300*e) :=
        Nat.mul_le_mul_left 6 (le_trans (Nat.mul_le_mul_right _ (by omega)) bound)
      _ = _ := by ring
  exact_mod_cast t

theorem minDegCap_eight (m : ℕ) (hm : 33 ≤ m) :
    3 * (m : ℝ) * 2^m / 10600 ≤ logb 2 (Fiber75.minDegCap m) :=
  eight_lower _ Bridge79.reference m hm

#print axioms eight_seed
#print axioms eight_lower
#print axioms minDegCap_eight
end ExternalEight
