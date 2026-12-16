import GammaTheta

/- A smaller uniform denominator using two short applications of Dense.step.
   Same upper recursion and same Markov degree. No modification to Gamma. -/
namespace ExternalSharper
set_option exponentiation.threshold 4096
open Gamma.Dense Real

private lemma power_ratio (m : ℕ) (hm : m ≤ 62) :
    7 * 65536^m ≤ 8 * (65408:ℕ)^m := by
  have E : m+(62-m) = 62 := by omega
  have B : 7 * (65536:ℕ)^62 ≤ 8 * 65408^62 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (65408:ℕ)^(62-m) by positivity)
  calc
    _ ≤ 65536^(62-m) * (7 * 65536^m) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 65408 ≤ (65536:ℕ)) _)
    _ = 7 * 65536^62 := by
      rw [show (65536:ℕ)^62 = 65536^m * 65536^(62-m) by rw [← pow_add,E]]
      ring
    _ ≤ 8 * 65408^62 := B
    _ = _ := by
      rw [show (65408:ℕ)^62 = 65408^m * 65408^(62-m) by rw [← pow_add,E]]
      ring

private lemma base_numeric (k n d : ℕ) (hk : k = 4+d+n*16)
    (hn : 3 ≤ n) (hu : n ≤ 63) (hs : k+10 ≤ 26*n) :
    (k+10)*2^k ≤ 5300 * (448 * count 16 4 n d) := by
  have P : 2^k = 16 * 2^d * 65536 * 65536^(n-1) := by
    rw [show (16:ℕ) = 2^4 by decide, show (65536:ℕ) = 2^16 by decide,
        ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have T : count 16 4 n d = 15 * 2^d * n * 65408^(n-1) := by
    unfold count
    norm_num
  rw [P,T]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (7:ℕ) by decide)
  calc
    _ = (k+10)*(16*2^d*65536*(7*65536^(n-1))) := by ring
    _ ≤ (26*n)*(16*2^d*65536*(8*65408^(n-1))) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul_left _ (power_ratio _ (by omega)))
    _ = (26*16*65536*8) * (2^d*n*65408^(n-1)) := by ring
    _ ≤ (7*5300*448*15) * (2^d*n*65408^(n-1)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

private lemma small_numeric (k n d : ℕ) (hk : k = 1+d+n*7) (hn : 0 < n)
    (h : (k+10)*(2*128*128^(n-1)) ≤ 5300*n*112^(n-1)) :
    (k+10)*2^k ≤ 5300 * count 7 1 n d := by
  have P : 2^k = 2^d * (2*128*128^(n-1)) := by
    rw [show (128:ℕ) = 2^7 by decide, ← pow_mul,
        show 2 * 2^7 = (2:ℕ)^8 by decide, ← pow_add, ← pow_add]
    congr 1
    omega
  have T : count 7 1 n d = 2^d*n*112^(n-1) := by
    unfold count
    norm_num
  rw [P,T]
  calc
    _ = ((k+10)*(2*128*128^(n-1))) * 2^d := by ring
    _ ≤ (5300*n*112^(n-1)) * 2^d := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private lemma small_seed (k : ℕ) (hk : 32 ≤ k) (hu : k ≤ 52) :
    ∃ e : ℕ, Seed k (face k) (5 ^ e) ∧ (k+10)*2^k ≤ 5300*e := by
  let n := if k ≤ 36 then 4 else if k ≤ 43 then 5 else 6
  let d := k-1-n*7
  have hn : 0 < n := by unfold n; split_ifs <;> omega
  have hd : 0 < d := by unfold d n; split_ifs <;> omega
  have dim : k = 1+d+n*7 := by unfold d n; split_ifs <;> omega
  have hf : face k ≤ 1+n*(1+2) := by unfold face n; split_ifs <;> omega
  have small := padded 7 4 (by decide) (by decide)
  have main := (step 7 1 d n 5 (by decide) hd hn (by decide) small).shrink hf
  rw [← dim] at main
  refine ⟨_, main, small_numeric k n d dim hn ?_⟩
  unfold n
  split_ifs <;> norm_num <;> omega

private lemma special_seed :
    ∃ e : ℕ, Seed 68 (face 68) (5 ^ e) ∧ (68+10)*2^68 ≤ 5300*e := by
  have A := padded 8 5 (by decide) (by decide)
  have B := step 8 2 1 2 5 (by decide) (by decide) (by decide) (by decide) A
  have C : Seed 19 (5+3) (5 ^ count 8 2 2 1) := B.shrink (by decide)
  have M := (step 19 5 6 3 _ (by decide) (by decide) (by decide) (by decide) C).shrink
    (show face 68 ≤ 1+3*(5+2) by decide)
  rw [← pow_mul] at M
  exact ⟨_, M, by decide +kernel⟩

theorem sharper_seed (k : ℕ) (hk : 32 ≤ k) :
    ∃ e : ℕ, Seed k (face k) (5 ^ e) ∧ (k+10)*2^k ≤ 5300*e := by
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
    have A := padded 7 4 (by decide) (by decide)
    have small : Seed 16 7 (5 ^ 448) :=
      step 7 1 1 2 5 (by decide) (by decide) (by decide) (by decide) A
    have main := (step 16 4 d n _ (by decide) hd (by omega) (by decide) small).shrink hf
    rw [← dim,← pow_mul] at main
    exact ⟨_, main, base_numeric k n d dim hn hu hs⟩

theorem sharper_lower (D : ℕ → ℕ) (hD : Spec79.Reference D) (m : ℕ) (hm : 33 ≤ m) :
    (m : ℝ) * 2^m / 5300 ≤ logb 2 (D m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨e,seed,bound⟩ := sharper_seed k (by omega)
  have low : 2 ^ (2*e) ≤ D (k+1) := by
    rw [pow_mul]
    exact le_trans (Nat.pow_le_pow_left (by decide) _) (seed.force (by omega) D hD)
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ) ^ (2*e) ≤ D (k+1) by exact_mod_cast low)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  apply le_trans _ L
  apply (div_le_iff₀ (by positivity)).mpr
  have t : (k+1)*2^(k+1) ≤ (2*e)*5300 := by
    rw [pow_succ,← mul_assoc]
    exact (Nat.mul_le_mul_right 2 (le_trans (Nat.mul_le_mul_right _ (by omega)) bound)).trans_eq
      (by ring)
  exact_mod_cast t

theorem minDegCap_sharper (m : ℕ) (hm : 33 ≤ m) :
    (m : ℝ) * 2^m / 5300 ≤ logb 2 (Fiber75.minDegCap m) :=
  sharper_lower _ Bridge79.reference m hm

#print axioms sharper_seed
#print axioms sharper_lower
#print axioms minDegCap_sharper
end ExternalSharper
