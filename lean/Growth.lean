import IntegralSmith
import Seed176
import Seed117751
import Forced202

namespace SmithMarkov
open Filter Real

/-- At the lower scale unbounded growth is possible, hence the extended reals. -/
private lemma rate_of_family (D : ℕ → ℕ) (b m d : ℕ) (hb : 0 < b) (hm : b ≤ m)
    (bound : ∀ j : ℕ, m * 2^j * b^(2^j-1 : ℕ) ≤ D (j+d)) :
    ↑(logb 2 b / 2^d) ≤
    liminf (fun k : ℕ => (↑(logb 2 (D k) / 2^k) : EReal)) atTop := by
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_ge_atTop d] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm d j]
  have low : b^(2^j : ℕ) ≤ D (j+d) := by
    refine le_trans ?_ (bound j)
    have h : 0 < 2^j := by positivity
    calc
      _ = b * b^(2^j-1 : ℕ) := by
        rw [← pow_succ',Nat.sub_add_cancel h]
      _ ≤ _ := Nat.mul_le_mul_right _ (le_trans hm (Nat.le_mul_of_pos_right _ (by positivity)))
  have lb := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (b:ℝ)^(2^j : ℕ) ≤ D (j+d) by exact_mod_cast low)
  rw [logb_pow] at lb
  push_cast at lb
  rw [EReal.coe_le_coe_iff,le_div_iff₀ (by positivity),pow_add]
  exact le_trans (le_of_eq (by field_simp)) lb

theorem lower_rate5 (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    ↑(logb 2 176 / 64) ≤
    liminf (fun k : ℕ => (↑(logb 2 (D k) / 2^k) : EReal)) atTop := by
  convert rate_of_family D 176 11334 6 (by decide) (by decide)
    (growth176 D hD) using 1
  norm_num

theorem lower_rate (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    ↑(logb 2 117751 / 128) ≤
    liminf (fun k : ℕ => (↑(logb 2 (D k) / 2^k) : EReal)) atTop := by
  convert rate_of_family D 117751 19682650 7 (by decide) (by decide)
    (growth117751 D hD) using 1
  norm_num

private lemma log_cap (k : ℕ) (hk : 0 < k) (hc : 0 < cap k) :
    logb 2 (cap k) ≤ (logb 2 (4/3) / 4) * (k * (2:ℝ)^k) := by
  have sq : (cap k)^2 * 3^(k * 2^k / 2) ≤ (2^k)^(2^k) :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.sqrt_le' _)
  have he : (↑(k * 2^k / 2 : ℕ) : ℝ) * 2 = k * (2:ℝ)^k := by
    have e : 2 ∣ k * 2^k := dvd_mul_of_dvd_right (dvd_pow_self _ hk.ne') _
    exact_mod_cast Nat.div_mul_cancel e
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (cap k : ℝ)^2 * 3^(k * 2^k / 2 : ℕ) ≤ ((2:ℝ)^k)^(2^k : ℕ) by exact_mod_cast sq)
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_pow,
    logb_pow,logb_self_eq_one (by norm_num)] at L
  rw [logb_div (by norm_num) (by norm_num),show (4:ℝ) = 2^2 by norm_num,
      logb_pow,logb_self_eq_one (by norm_num)]
  push_cast at L ⊢
  linarith only [L,congrArg (fun x : ℝ => x * logb 2 3) he]

private lemma normalized_upper (D : ℕ → ℕ) (hD : Spec79.Reference D) (k : ℕ) (hk : 0 < k) :
    logb 2 (D k) / (k * (2:ℝ)^k) ≤ logb 2 (4/3) / 4 + logb 2 6 / 2^k := by
  have bd : D k ≤ 6^k * cap k := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    apply le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    apply le_trans (degree_bound D hD n)
    rw [show (6:ℕ) = 2 * 3 by decide,mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  by_cases hd : D k = 0
  · have a := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 4/3)
    have b := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 6)
    simp only [hd,Nat.cast_zero,logb_zero,zero_div]
    positivity
  have hc : 0 < cap k := Nat.pos_of_ne_zero (fun e => hd (by simp [e] at bd; exact bd))
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (D k : ℝ) ≤ 6^k * cap k by exact_mod_cast bd)
  rw [logb_mul (by positivity) (by positivity),logb_pow] at L
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (L.trans (add_le_add_right (log_cap k hk hc) _))
  exact le_of_eq (by field_simp; ring)

theorem upper_rate (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    limsup (fun k : ℕ => (↑(logb 2 (D k) / (k * (2:ℝ)^k)) : EReal)) atTop ≤
    ↑(logb 2 (4/3) / 4) := by
  have hl : Tendsto (fun k : ℕ => logb 2 (4/3) / 4 + logb 2 6 / 2^k)
      atTop (nhds (logb 2 (4/3) / 4)) := by
    simpa using (tendsto_const_nhds (x := logb 2 (4/3) / 4)).add
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop (logb 2 6))
  refine le_trans (limsup_le_limsup ?_) (EReal.tendsto_coe.mpr hl).limsup_eq.le
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact EReal.coe_le_coe_iff.mpr (normalized_upper D hD k hk)

theorem lower_numeric : 0.1316 < logb 2 117751 / 128 := by
  have h : (2:ℕ)^10528 < 117751^625 := by decide +kernel
  have l := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ)^10528 < 117751^625 by exact_mod_cast h)
  rw [logb_pow,logb_pow,logb_self_eq_one (by norm_num)] at l
  push_cast at l
  linarith

theorem upper_numeric : logb 2 (4/3) / 4 < 0.1038 := by
  have h : (4:ℕ)^1250 < 2^519 * 3^1250 := by decide +kernel
  have l := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (4:ℝ)^1250 < 2^519 * 3^1250 by exact_mod_cast h)
  rw [logb_mul (by positivity) (by positivity), logb_pow,logb_pow,logb_pow,
      logb_self_eq_one (by norm_num)] at l
  rw [logb_div (by norm_num) (by norm_num)]
  push_cast at l
  linarith

theorem growth_bounds (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    (↑(logb 2 117751 / 128) ≤ liminf (fun k : ℕ => (↑(logb 2 (D k) / 2^k) : EReal)) atTop) ∧
    (limsup (fun k : ℕ => (↑(logb 2 (D k) / (k * (2:ℝ)^k)) : EReal)) atTop ≤
      ↑(logb 2 (4/3) / 4)) :=
  ⟨lower_rate D hD,upper_rate D hD⟩

#print axioms growth_bounds
#print axioms lower_rate5
#print axioms lower_rate
#print axioms rate_of_family
#print axioms log_cap
#print axioms normalized_upper
#print axioms upper_rate
#print axioms lower_numeric
#print axioms upper_numeric
end SmithMarkov
