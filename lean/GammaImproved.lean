import GammaTheta

/- A different base case for the dense recursion. The original construction
   and exponent in GammaTheta are unchanged. Only the lower certificate
   is replaced on dimensions 32 through 1023. -/
namespace ExternalReview
open Gamma.Dense Real

private lemma power_ratio (m : ℕ) (hm : m ≤ 77) :
    8192^m ≤ 4 * (8064:ℕ)^m := by
  have E : m+(77-m) = 77 := by omega
  have B : (8192:ℕ)^77 ≤ 4 * 8064^77 := by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (8064:ℕ)^(77-m) by positivity)
  calc
    _ ≤ 8192^(77-m) * 8192^m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 8064 ≤ (8192:ℕ)) _)
    _ = 8192^77 := by rw [mul_comm, ← pow_add, E]
    _ ≤ 4 * 8064^77 := B
    _ = _ := by rw [show (8064:ℕ)^77 = 8064^m * 8064^(77-m) by rw [← pow_add,E]]; ring

private lemma base_numeric (k n d : ℕ) (hk : k = 4+d+n*13)
    (hn : 2 ≤ n) (hu : n ≤ 78) (hs : k+10 ≤ 27*n) :
    (k+10)*2^k ≤ 2^20 * count 13 4 n d := by
  have P : 2^k = 16 * 2^d * 8192 * 8192^(n-1) := by
    rw [show (16:ℕ) = 2^4 by decide, show (8192:ℕ) = 2^13 by decide,
        ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have T : count 13 4 n d = 15 * 2^d * n * 8064^(n-1) := by
    unfold count
    norm_num
  rw [P,T]
  calc
    _ ≤ (27*n)*(16*2^d*8192*(4*8064^(n-1))) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul_left _ (power_ratio _ (by omega)))
    _ = (27*16*8192*4) * (2^d*n*8064^(n-1)) := by ring
    _ ≤ (2^20*15) * (2^d*n*8064^(n-1)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

theorem improved_seed (k : ℕ) (hk : 32 ≤ k) :
    ∃ e : ℕ, Seed k (face k) (5 ^ e) ∧ (k+10)*2^k ≤ 2^20*e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 1024 ≤ k
    · obtain ⟨hj,lt,up⟩ := root _ h
      obtain ⟨hr,hn,hd,hj',dim,hf,ineq⟩ := params k k.sqrt hj (Nat.sqrt_le k) up
      obtain ⟨e, seed, bound⟩ := ih _ lt hj
      have main := (step _ _ _ _ _ hr hd hn hj' seed).shrink hf
      rw [← dim,← pow_mul] at main
      exact ⟨_, main, ineq.trans ((Nat.mul_le_mul_right _ bound).trans_eq (Nat.mul_assoc ..))⟩
    let n := (k-5)/13
    let d := k-4-n*13
    have hn : 2 ≤ n := by unfold n; omega
    have hu : n ≤ 78 := by unfold n; omega
    have hd : 0 < d := by unfold d n; omega
    have dim : k = 4+d+n*13 := by unfold d n; omega
    have hf : face k ≤ 1+n*(4+2) := by unfold face n; omega
    have hs : k+10 ≤ 27*n := by unfold n; omega
    have small := padded 13 7 (by decide) (by decide)
    have main := (step 13 4 d n 5 (by decide) hd (by omega) (by decide) small).shrink hf
    rw [← dim] at main
    exact ⟨_, main, base_numeric k n d dim hn hu hs⟩

theorem improved_lower (D : ℕ → ℕ) (hD : Spec79.Reference D) (m : ℕ) (hm : 33 ≤ m) :
    (m : ℝ) * 2^m / 2^20 ≤ logb 2 (D m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨e,seed,bound⟩ := improved_seed k (by omega)
  have low : 2 ^ (2*e) ≤ D (k+1) := by
    rw [pow_mul]
    exact le_trans (Nat.pow_le_pow_left (by decide) _) (seed.force (by omega) D hD)
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ) ^ (2*e) ≤ D (k+1) by exact_mod_cast low)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  apply le_trans _ L
  apply (div_le_iff₀ (by positivity)).mpr
  have t : (k+1)*2^(k+1) ≤ (2*e)*2^20 := by
    rw [pow_succ,← mul_assoc]
    exact (Nat.mul_le_mul_right 2 (le_trans (Nat.mul_le_mul_right _ (by omega)) bound)).trans_eq
      (by ring)
  exact_mod_cast t

theorem minDegCap_improved (m : ℕ) (hm : 33 ≤ m) :
    (m : ℝ) * 2^m / 2^20 ≤ logb 2 (Fiber75.minDegCap m) :=
  improved_lower _ Bridge79.reference m hm

#print axioms improved_seed
#print axioms improved_lower
#print axioms minDegCap_improved
end ExternalReview
