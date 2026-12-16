import GammaGrowth
/-! Quantitative recursion for the dense construction. It proves an
unconditional numerical theorem on the recursively defined exponent.
The final transfer here explicitly takes the finite construction as input. -/
namespace Gamma.Dense
set_option exponentiation.threshold 2048

def face (j : ℕ) := j/4 + 3
def count (j r n d : ℕ) : ℕ :=
  (2^r-1) * 2^d * n * (2^j - 2^(r+3))^(n-1)

private lemma exp4 (r : ℕ) (h : 8 ≤ r) : 4*r+3 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ r h ih => rw [pow_succ]; omega

private lemma loss (j p q m : ℕ) (hj : 0 < j) (hp : j^2*p ≤ q) (hm : m ≤ j) :
    (j-1)*q^m ≤ j*(q-p)^m := by
  have pq : p ≤ q := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hp
  have aux (l : ℕ) : j^2*q^l ≤ j^2*(q-p)^l + l*q^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h := Nat.mul_le_mul_right q ih
      have g : (j^2*p)*(q-p)^l ≤ q*q^l :=
        Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      rw [pow_succ q l,pow_succ (q-p) l]
      nlinarith only [h,g,congrArg (fun z => j^2*(q-p)^l*z) (Nat.sub_add_cancel pq)]
  apply Nat.le_of_mul_le_mul_left _ hj
  have e : j = j-1+1 := by omega
  nlinarith only [aux m,Nat.mul_le_mul_right (q^m) hm,
    congrArg (fun z => j*z*q^m) e]

lemma params (k j : ℕ) (hj : 32 ≤ j) (lo : j*j ≤ k) (up : k ≤ j*j+2*j) :
    let r := j/4
    let n := j-1
    let d := k-n*j-r
    0 < r ∧ 0 < n ∧ 0 < d ∧ r+3 < j ∧ k = r+d+n*j ∧
    face k ≤ 1+n*(r+2) ∧ (k+10)*2^k ≤ (j+10)*2^j*count j r n d := by
  let r := j/4
  let n := j-1
  let d := k-n*j-r
  have hr : 8 ≤ r := by unfold r; omega
  have hnj : n*j+j = j*j := by
    rw [← Nat.succ_mul]
    congr 1
    unfold n; omega
  have hn : n+1=j := by unfold n; omega
  have K : k = r+d+n*j := by unfold d; omega
  have hface : face k ≤ 1+n*(r+2) := by
    have low : j ≤ 4*r+3 := by unfold r; omega
    have G := Nat.mul_le_mul_left n low
    unfold face
    nlinarith [show 4*(k/4) ≤ k by omega]
  have jp : 0 < j := by omega
  have rp : r+3 < j := by unfold r; omega
  have L : j ≤ 2^r := le_trans (by unfold r; omega) (exp4 _ hr)
  have size : j^2*2^(r+3) ≤ 2^j := by
    calc
      _ ≤ (2^r)^2*2^(r+3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left L _)
      _ = 2^(r*2+(r+3)) := by rw [pow_add 2 (r*2),pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
  refine ⟨by omega,by omega,by change 0 < d; unfold d; omega,rp,K,hface,?_⟩
  have f : (k+10)*j^2 ≤ (j+10)*n*n*n := by
    have h := Nat.mul_le_mul_right (j^2) (Nat.add_le_add_right up 10)
    apply le_trans h
    rw [← hn]
    have h0 : 31 ≤ n := by omega
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h0
    rw [hv]
    ring_nf
    gcongr <;> omega
  have g : n * 2^r ≤ j*(2^r-1) := by
    have e : 2^r-1+1 = 2^r := by omega
    nlinarith [congrArg (fun x => j*x) e,congrArg (fun x => x*2^r) hn]
  have b : n * (2^j)^(n-1) ≤ j*(2^j-2^(r+3))^(n-1) :=
    loss _ _ _ _ jp size (by omega)
  have part : 2^k = 2^r * 2^d * 2^j * (2^j)^(n-1) := by
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    congr 1
    have A : n-1+1=n := by omega
    nlinarith [congrArg (fun x => j*x) A]
  change (k+10)*2^k ≤ (j+10)*2^j*count j r n d
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j^2 by positivity)
  rw [part]
  calc
    _ = ((k+10)*j^2)*(2^r * 2^d * 2^j * (2^j)^(n-1)) := by ring
    _ ≤ ((j+10)*n*n*n)*(2^r * 2^d * 2^j * (2^j)^(n-1)) := Nat.mul_le_mul_right _ f
    _ = ((j+10)*n*2^d*2^j) * ((n*2^r)*(n*(2^j)^(n-1))) := by ring
    _ ≤ ((j+10)*n*2^d*2^j) * ((j*(2^r-1))*(j*(2^j-2^(r+3))^(n-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul g b)
    _ = _ := by unfold count; ring

lemma root (k : ℕ) (hk : 1024 ≤ k) :
    32 ≤ k.sqrt ∧ k.sqrt < k ∧ k ≤ k.sqrt*k.sqrt + 2*k.sqrt := by
  have A := Nat.sqrt_le k
  have B := Nat.lt_succ_sqrt k
  have h : 32 ≤ k.sqrt := by
    by_contra! h
    nlinarith
  exact ⟨h,by nlinarith,by nlinarith⟩

def exponent (k : ℕ) : ℕ :=
  if _h : 1024 ≤ k then
    let j := k.sqrt
    exponent j * count j (j/4) (j-1) (k-(j-1)*j-j/4)
  else 1
termination_by k
decreasing_by exact (root k _h).2.1

theorem rate (k : ℕ) : (k+10)*2^k ≤ 2^1034 * exponent k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [exponent]
    split <;> rename_i h
    · obtain ⟨hj,lt,up⟩ := root _ h
      have H := (params _ _ hj (Nat.sqrt_le k) up).2.2.2.2.2.2
      exact H.trans ((Nat.mul_le_mul_right _ (ih _ lt)).trans_eq (Nat.mul_assoc ..))
    · rw [mul_one]
      calc
        _ ≤ 2^11 * 2^1023 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
        _ = _ := (pow_add 2 11 1023).symm

open Filter Real in
theorem rate_transfer (D : ℕ → ℕ)
    (finite_bound : ∀ k ≥ 32, 5 ^ exponent k ≤ D (k+1)) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ) * 2^k / 2^1035 ≤ logb 2 (D k) := by
  filter_upwards [eventually_ge_atTop 33] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have low : 2 ^ exponent k ≤ D (k+1) :=
    le_trans (Nat.pow_le_pow_left (by decide) _) (finite_bound k (by omega))
  have L := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity)
    (show (2:ℝ) ^ exponent k ≤ D (k+1) by exact_mod_cast low)
  rw [logb_pow,logb_self_eq_one (by norm_num),mul_one] at L
  apply le_trans _ L
  apply (div_le_iff₀ (by positivity)).mpr
  have h : (k+1)*2^(k+1) ≤ exponent k * 2^1035 := by
    rw [pow_succ,← mul_assoc,show (1035:ℕ)=1034+1 by decide,pow_succ,← mul_assoc,mul_comm (exponent k)]
    exact Nat.mul_le_mul_right 2 (le_trans (Nat.mul_le_mul_right _ (by omega)) (rate k))
  exact_mod_cast h
#print axioms rate
#print axioms rate_transfer
end Gamma.Dense
