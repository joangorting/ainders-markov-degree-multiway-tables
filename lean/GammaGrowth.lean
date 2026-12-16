import GammaSerialize
import GammaMoment

/-! A superconstant improvement in the exponent for the ternary
no-k-way interaction model. -/
noncomputable section
namespace Gamma
open Filter Real

theorem sqrt_bound (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
      c * Real.sqrt k * 2^k ≤ logb 2 (D k) := by
  obtain ⟨i,j,C,ne,all⟩ := serial_bound D hD
  let c : ℝ := 1 / (96 * 2^(C+3))
  refine ⟨c,by unfold c; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*C+8)] with k hk
  let n := (k-C)/4
  let d := (k-C)%4
  have K : k = 4*n + C + d := by unfold n d; omega
  have D3 : d ≤ 3 := by unfold d; omega
  have hn : 1 ≤ n := by omega
  have kn : k ≤ 9*n := by omega
  have H : 2 ^ Mscore i j n ≤ D k := K.symm ▸ all n d
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ) ^ Mscore i j n ≤ D k by exact_mod_cast H)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  have sk : Real.sqrt k ≤ 3 * Real.sqrt n := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast kn
  have ek : (2:ℝ)^k ≤ 16^n * 2^(C+3) := by
    rw [show (16:ℝ) = 2^4 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ c * (3 * Real.sqrt n) * (16^n * 2^(C+3)) := by
      have cp : 0 < c := by unfold c; positivity
      gcongr
    _ = 16^n * Real.sqrt n / 32 := by unfold c; field_simp; ring
    _ ≤ _ := (walk_abs i j ne n hn).trans L

theorem factor_gap_broken (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    Tendsto (fun k : ℕ => logb 2 (D k) / 2^k) atTop atTop := by
  obtain ⟨c,hc,H⟩ := sqrt_bound D hD
  have ht : Tendsto (fun k : ℕ => c * Real.sqrt k) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [H] with k hk
  exact (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr hk

theorem degree_growth :
    Tendsto (fun k : ℕ => logb 2 (Fiber75.minDegCap k) / 2^k) atTop atTop :=
  factor_gap_broken _ Bridge79.reference

#print axioms serial_bound
#print axioms sqrt_bound
#print axioms factor_gap_broken
#print axioms degree_growth
end Gamma
