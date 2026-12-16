import QBinary
import QTransfer
import QUpper
import QCertificate
import QExample

/- Exact order for all fixed alphabets with at least three levels. -/
namespace GammaQ
open Real Asymptotics Filter

theorem degree_growth (q : ℕ) (hq : 3 ≤ q) (m : ℕ) (hm : 33 ≤ m) :
    ∃ e : ℕ, 2^e ≤ minDegCap q m ∧ m*(q-1)^m ≤ 425*(q-1)^11*e := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have : NeZero b := ⟨by omega⟩
  obtain ⟨e,⟨G,s,hg⟩,le⟩ := uniform_witness (B := b) (by omega) k (by omega)
  exact ⟨3*e,by rw [pow_mul]; exact s.force (by omega) hg,le⟩

theorem log_lower_of_cap (q : ℕ) (hq : 3 ≤ q) (m : ℕ) (hm : 33 ≤ m) {D : ℕ}
    (cap : minDegCap q m ≤ D) :
    1 / (425 * (↑(q-1 : ℕ) : ℝ)^11) ≤ logb 2 D / ((m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) := by
  obtain ⟨e,p,h⟩ := degree_growth q hq m hm
  have b : 0 < q-1 := by omega
  have l := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ)^e ≤ D by exact_mod_cast p.trans cap)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at l
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (logb _ _)]
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left l (by positivity))

theorem minDegCap_q_lower_all (q : ℕ) (hq : 3 ≤ q) (m : ℕ) (hm : 33 ≤ m) :
    1 / (425 * (↑(q-1 : ℕ) : ℝ)^11) ≤
      logb 2 (minDegCap q m) / ((m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) :=
  log_lower_of_cap q hq m hm le_rfl

theorem minDegCap_q_lower (q : ℕ) (hq : 4 ≤ q) (m : ℕ) (hm : 33 ≤ m) :
    1 / (425 * (↑(q-1 : ℕ) : ℝ)^11) ≤
      logb 2 (minDegCap q m) / ((m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) :=
  minDegCap_q_lower_all q (by omega) m hm

theorem direct_basis_q (q : ℕ) (hq : 3 ≤ q) (m : ℕ) (hm : 33 ≤ m)
    (M : Finset (Table q m)) (hM : basis M) :
    ∃ z ∈ M, z ≠ 0 ∧ kerZ z ∧ 1 / (425 * (↑(q-1 : ℕ) : ℝ)^11) ≤
      logb 2 (degree z) / ((m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) := by
  have bd : minDegCap q m ≤ M.sup degree :=
    (reference ..).mpr ⟨M,hM,fun _ e => Finset.le_sup (f := degree) e⟩
  have nz : M.Nonempty := by
    obtain ⟨e,p,_⟩ := degree_growth q hq m hm
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sup_empty] at bd
    exact (by positivity : 0 < 2^e).not_ge (p.trans bd)
  obtain ⟨z,hz,h⟩ := Finset.exists_mem_eq_sup M nz degree
  exact ⟨z,hz,(hM.1 _ hz).1,(hM.1 _ hz).2,log_lower_of_cap q hq m hm (bd.trans_eq h)⟩

theorem minDegCap_q_upper (q : ℕ) (hq : 3 ≤ q) :
    (fun m => logb 2 (minDegCap q m)) =O[atTop]
      (fun m => (m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  have : NeZero b := ⟨by omega⟩
  exact upper_order b

theorem minDegCap_q_theta (q : ℕ) (hq : 3 ≤ q) :
    (fun m => logb 2 (minDegCap q m)) =Θ[atTop]
      (fun m => (m:ℝ) * (↑(q-1 : ℕ) : ℝ)^m) := by
  refine ⟨minDegCap_q_upper q hq,isBigO_iff.mpr ⟨425 * (↑(q-1 : ℕ) : ℝ)^11,?_⟩⟩
  filter_upwards [eventually_ge_atTop 33] with m hm
  have b : 0 < q-1 := by omega
  have l := minDegCap_q_lower_all q hq m hm
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (logb _ _)] at l
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (logNat_nonneg _)]
  exact l

#print axioms degree_growth
#print axioms minDegCap_q_lower
#print axioms minDegCap_q_lower_all
#print axioms direct_basis_q
#print axioms minDegCap_q_upper
#print axioms minDegCap_q_theta
end GammaQ
