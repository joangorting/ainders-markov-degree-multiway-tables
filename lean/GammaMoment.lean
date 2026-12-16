import GammaWord
/-! Second and fourth moments of a lazy symmetric walk on the integers. -/
noncomputable section
namespace Gamma
open Finset Real

lemma weight_split (i j : A) (ne : i ≠ j) (f : ℤ → ℝ) :
    ∑ a, f (weight i j a) = f 1 + f (-1) + 14 * f 0 := by
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
  have c : #((univ.erase i).erase j) = 14 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ j⟩),card_erase_of_mem (mem_univ i)]
    simp [A,Cube,Bit]
  have z : ∑ a ∈ (univ.erase i).erase j, f (weight i j a) = 14 * f 0 := by
    rw [sum_congr (s₂ := (univ.erase i).erase j) (g := fun _ => f 0) rfl (fun a ha => by
      simp only [mem_erase] at ha
      simp [weight,ha.1,ha.2.1]),sum_const,c]
    simp
  rw [z]
  simp [weight,ne.symm]
  ring

def moment (i j : A) (n r : ℕ) := ∑ x : Fin n → A, (score i j x : ℝ)^r
lemma moments (i j : A) (ne : i ≠ j) (n : ℕ) :
    moment i j n 2 = 16^n * n / 8 ∧
    moment i j n 4 = 16^n * (n / 8 + 3 * n * ((n:ℝ) - 1) / 64) := by
  induction n with
  | zero => simp [moment,score]
  | succ n ih =>
    have step (r) : moment i j (n+1) r =
        ∑ x : Fin n → A, (((1 + (score i j x:ℝ))^r) + (-1 + (score i j x:ℝ))^r +
          14 * (score i j x:ℝ)^r) := by
      unfold moment
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)), Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro x _
      have h := weight_split i j ne (fun t => ((t:ℝ) + score i j x)^r)
      simpa [score,Fin.sum_univ_succ] using h
    have card : ∑ _x : Fin n → A, (2:ℝ) = 16^n * 2 := by
      simp [A,Cube,Bit]
    constructor
    · have eq : moment i j (n+1) 2 = 16 * moment i j n 2 + 16^n * 2 := by
        rw [step,← card]
        unfold moment
        rw [mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      rw [eq,ih.1,pow_succ,Nat.cast_succ]; ring
    · have eq : moment i j (n+1) 4 = 16 * moment i j n 4 + 12 * moment i j n 2 + 16^n * 2 := by
        rw [step,← card]
        unfold moment
        rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        ring
      rw [eq,ih.1,ih.2,pow_succ,Nat.cast_succ]; ring

lemma walk_abs (i j : A) (ne : i ≠ j) (n : ℕ) (hn : 1 ≤ n) :
    16^n * Real.sqrt n / 32 ≤ (∑ x : Fin n → A, (score i j x).natAbs : ℕ) := by
  let t := Real.sqrt n
  have hp : (0:ℝ) < t := by unfold t; positivity
  have sqt : t^2 = (n:ℝ) := sq_sqrt (by positivity)
  have aux (x : ℝ) : (2*t)^2*x^2 ≤ x^4 + (2*t)^3*|x| := by
    rw [← sq_abs x,show x^4 = |x|^4 by rw [Even.pow_abs (by decide : Even 4)]]
    rcases le_total |x| (2*t) with h|h
    · have H := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*t)^2 * |x| by positivity)
      nlinarith only [H,show 0 ≤ |x|^4 by positivity]
    · have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
        (show 0 ≤ |x|^2 by positivity)
      nlinarith only [H,show 0 ≤ (2*t)^3*|x| by positivity]
  let S := ∑ x : Fin n → A, (score i j x).natAbs
  have H : (2*t)^2 * moment i j n 2 ≤ moment i j n 4 + (2*t)^3 * (S:ℝ) := by
    unfold moment S
    rw [Nat.cast_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simpa using aux (score i j x)
  obtain ⟨e,f⟩ := moments i j ne n
  rw [e,f] at H
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  have B : 0 ≤ 16^n * (n:ℝ) * ((n:ℝ)-1) := by
    have := sub_nonneg.mpr nn
    positivity
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (2*t)^3 by positivity)
  change (2*t)^3 * (16^n * t / 32) ≤ (2*t)^3 * (S:ℝ)
  rw [show (2*t)^3 * (16^n * t / 32) = 16^n * (t^2)^2 / 4 by ring,
      sqt]
  rw [mul_pow,sqt] at H
  nlinarith only [H,B,show (0:ℝ) ≤ 16^n * (n:ℝ) by positivity]
end Gamma
