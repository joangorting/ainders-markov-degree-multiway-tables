import SevenBounds
namespace Gamma.Dense.SevenBounds
open Real
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
private theorem check7 : ∀ i : Fin 2,
    (min (7*(i.val+4)+9) 40)*2^(7*(i.val+4)+2) ≤ 22*322*count 7 1 (i.val+4) 0 := by
  decide +kernel
private theorem check17 : ∀ i : Fin 92,
    (17*(i.val+2)+23)*2^(17*(i.val+2)+6) ≤ 22*322*(1152*count 17 5 (i.val+2) 0) := by
  decide +kernel

variable (s : Seed 7 5 4251286)
include s

theorem finite (k : ℕ) (hk : 32 ≤ k) :
    ∃ e : ℕ, 4251286^e ≤ Fiber75.minDegCap (k+1) ∧ (k+1)*2^(k+1) ≤ 22*322*e := by
  by_cases small : k < 40
  · let n := (k-2)/7
    let d := k-1-7*n
    have hn : 4 ≤ n ∧ n ≤ 5 := by unfold n; omega
    have hd : 0 < d := by unfold d n; omega
    have eq : k = 1+d+n*7 := by unfold n d; omega
    have t := step 7 1 d n _ (by decide) hd (by omega) (by decide) (s.shrink (by decide))
    rw [← eq] at t
    refine ⟨_,t.force (by omega) _ Bridge79.reference,?_⟩
    have h := check7 ⟨n-4,by omega⟩
    dsimp only at h
    rw [show n-4+4 = n by omega] at h
    have hd' : d ≤ 7 := by unfold d n; omega
    rw [show k+1 = (7*n+2)+d by omega, pow_add]
    refine le_trans (Nat.mul_le_mul_right _ (show (7*n+2)+d ≤ min (7*n+9) 40 by omega)) ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right (2^d) h).trans_eq (by unfold count; ring)
  by_cases mid : k < 1600
  · let n := (k-6)/17
    let d := k-5-17*n
    have hn : 2 ≤ n ∧ n ≤ 93 := by unfold n; omega
    have hd : 0 < d := by unfold d n; omega
    have eq : k = 5+d+n*17 := by unfold n d; omega
    have t := step 17 5 d n _ (by decide) hd (by omega) (by decide)
      ((middle s).shrink (by decide))
    rw [← eq,← pow_mul] at t
    refine ⟨_,t.force (by omega) _ Bridge79.reference,?_⟩
    have h := check17 ⟨n-2,by omega⟩
    dsimp only at h
    rw [show n-2+2 = n by omega] at h
    have hd' : d ≤ 17 := by unfold d n; omega
    rw [show k+1 = (17*n+6)+d by omega, pow_add]
    refine le_trans (Nat.mul_le_mul_right _ (show (17*n+6)+d ≤ 17*n+23 by omega)) ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right (2^d) h).trans_eq (by unfold count; ring)
  have t := step 17 5 1 2 _ (by decide) (by decide) (by decide) (by decide)
    ((middle s).shrink (by decide))
  rw [← pow_mul] at t
  have t' : Seed 40 (face 40) (4251286^(1152*count 17 5 2 1)) := t.shrink (by decide)
  obtain ⟨N,u,h⟩ := protected_lift (by decide) t' k (by omega)
  rw [← pow_mul] at u
  refine ⟨_,u.force (by omega) _ Bridge79.reference,?_⟩
  have bound : 2*((40+10)*2^40) ≤ 22*322*(1152*count 17 5 2 1) := by decide +kernel
  calc
    _ ≤ (k+10)*2^(k+1) := by gcongr; omega
    _ = 2*((k+10)*2^k) := by ring
    _ ≤ 2*((40+10)*2^40*N) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [← mul_assoc, ← mul_assoc (22*322)]; exact Nat.mul_le_mul_right N bound

theorem pointwise (m : ℕ) (hm : 33 ≤ m) :
    1/322 ≤ logb 2 (Fiber75.minDegCap m) / ((m:ℝ)*2^m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨e,low,bd⟩ := finite s k (by omega)
  have h : (2:ℝ)^(22*e) ≤ Fiber75.minDegCap (k+1) := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (2:ℝ)^22 ≤ 4251286 by norm_num) e).trans
      (by exact_mod_cast low)
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h) (by positivity))
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [mul_right_comm] at bd
  exact_mod_cast bd

#print axioms pointwise
end Gamma.Dense.SevenBounds
