import QStep
/- At b=2 use width 13 in the upper part of the starting range.
   The same dense theorem and square-root parameters then apply. -/
namespace GammaQ
open ReviewQ

private lemma ratioDown {x y c j m : ℕ} (hy : 0 < y) (le : y ≤ x)
    (test : x^m ≤ c*y^m) (hj : j ≤ m) : x^j ≤ c*y^j := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hy (m-j))
  calc
    _ ≤ x^j * x^(m-j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = x^m := by rw [← pow_add,Nat.add_sub_of_le hj]
    _ ≤ c*y^m := test
    _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]

private lemma starter {k j n d C : ℕ} (s : Witness 2 j 7 1) (hj : 7 < j)
    (hn : 0 < n) (hd : 0 < d) (hk : k = 1+d+n*j) (hf : face k ≤ 1+n*6)
    (size : k+10 ≤ 17*n) (coef : 17*2*2^j*C ≤ 1275*2^10)
    (loss : (2^j)^(n-1) ≤ C*(2^j-2^7)^(n-1)) :
    ∃ e, Witness 2 k (face k) e ∧ (k+10)*2^k ≤ 1275*2^10*e := by
  refine ⟨_,dense (by decide) j 7 1 1 n d k _ s (by decide) hn hd hj le_rfl hk hf,?_⟩
  have part : 2^k = 2*2^d*2^j*(2^j)^(n-1) := by
    rw [← pow_mul,← pow_succ' 2 d,← pow_add,← pow_add]
    congr 1
    have := congrArg (fun x => x*j) (Nat.sub_add_cancel hn)
    dsimp at this
    nlinarith
  rw [part,one_mul]
  calc
    _ ≤ 17*n*(2*2^d*2^j*(C*(2^j-2^7)^(n-1))) :=
      Nat.mul_le_mul size (Nat.mul_le_mul_left _ loss)
    _ = (17*2*2^j*C)*ReviewQ.count 2 j 1 n d := by unfold ReviewQ.count; norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right _ coef

theorem binary_witness (k : ℕ) (hk : 32 ≤ k) :
    ∃ e, Witness 2 k (face k) e ∧ (k+10)*2^k ≤ 1275*2^10*e := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 1024 ≤ k
    · obtain ⟨hj,lt,up⟩ := root _ h
      obtain ⟨hr,hn,hd,hj',eq,hf,bd⟩ := params 2 le_rfl _ _ hj (Nat.sqrt_le k) up
      obtain ⟨e,s,le⟩ := ih _ lt hj
      exact ⟨_,dense le_rfl _ _ _ _ _ _ _ _ s hr hn hd hj' le_rfl eq hf,
        bd.trans ((Nat.mul_le_mul_right _ le).trans_eq (Nat.mul_assoc ..))⟩
    by_cases h' : k < 128
    · let n := (k-2)/10
      refine starter (j := 10) (C := 5) (n := n) (d := k-1-n*10) (base le_rfl)
        (by decide) (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
        (by unfold face n; omega) (by unfold n; omega) (by decide) ?_
      exact ratioDown (m := 11) (by decide) (by decide) (by decide +kernel) (by unfold n; omega)
    let n := (k-2)/13
    have s : Witness 2 13 7 1 :=
      ⟨-8,(Eight.paddedAt (B := 2) le_rfl 9).weaken (by decide),by norm_num⟩
    refine starter (C := 4) (n := n) (d := k-1-n*13) s
      (by decide) (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
      (by unfold face n; omega) (by unfold n; omega) (by decide) ?_
    exact ratioDown (m := 77) (by decide) (by decide) (by decide +kernel) (by unfold n; omega)

theorem uniform_witness {B : ℕ} [NeZero B] (hb : 2 ≤ B) (k) (hk : 32 ≤ k) :
    ∃ e, Witness B k (face k) e ∧ (k+1)*B^(k+1) ≤ 425*B^11*(3*e) := by
  rcases hb.eq_or_lt with e|h
  · subst B
    obtain ⟨e,s,le⟩ := binary_witness k hk
    refine ⟨e,s,?_⟩
    rw [pow_succ,← mul_assoc]
    exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right (2^k)
      (by omega : k+1 ≤ k+10)).trans le)).trans_eq (by ring)
  exact ⟨_,witnesses h _ hk,shifted _ _ h hk⟩

#print axioms uniform_witness
end GammaQ
