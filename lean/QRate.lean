import Mathlib.Tactic
/- Adapted from Ainders Math Lab, GammaRecurrence.lean.
   Arithmetic ONLY. No assertion here constructs a circuit or a Markov basis. -/
namespace ReviewQ
set_option maxHeartbeats 2500000
def face (j : ℕ) := j/4 + 6
def count (b j r n d : ℕ) : ℕ :=
  (b^r-1) * b^d * n * (b^j - b^(r+6))^(n-1)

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

lemma params (b : ℕ) (hb : 2 ≤ b) (k j : ℕ) (hj : 32 ≤ j) (lo : j*j ≤ k) (up : k ≤ j*j+2*j) :
    let r := j/4
    let n := j-1
    let d := k-n*j-r
    0 < r ∧ 0 < n ∧ 0 < d ∧ r+6 < j ∧ k = r+d+n*j ∧
    face k ≤ 1+n*(r+5) ∧ (k+10)*b^k ≤ (j+10)*b^j*count b j r n d := by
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
  have hface : face k ≤ 1+n*(r+5) := by
    have low : j ≤ 4*r+3 := by unfold r; omega
    have G := Nat.mul_le_mul_left n low
    unfold face
    nlinarith [show 4*(k/4) ≤ k by omega]
  have jp : 0 < j := by omega
  have rp : r+6 < j := by unfold r; omega
  have L : j ≤ b^r := le_trans (by unfold r; omega) ((exp4 _ hr).trans (Nat.pow_le_pow_left hb _))
  have size : j^2*b^(r+6) ≤ b^j := by
    calc
      _ ≤ (b^r)^2*b^(r+6) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left L _)
      _ = b^(r*2+(r+6)) := by rw [pow_add b (r*2),pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold r; omega)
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
  have g : n * b^r ≤ j*(b^r-1) := by
    have e : b^r-1+1 = b^r := by omega
    nlinarith [congrArg (fun x => j*x) e,congrArg (fun x => x*b^r) hn]
  have bulk : n * (b^j)^(n-1) ≤ j*(b^j-b^(r+6))^(n-1) :=
    loss _ _ _ _ jp size (by omega)
  have part : b^k = b^r * b^d * b^j * (b^j)^(n-1) := by
    rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    congr 1
    have A : n-1+1=n := by omega
    nlinarith [congrArg (fun x => j*x) A]
  change (k+10)*b^k ≤ (j+10)*b^j*count b j r n d
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j^2 by positivity)
  rw [part]
  calc
    _ = ((k+10)*j^2)*(b^r * b^d * b^j * (b^j)^(n-1)) := by ring
    _ ≤ ((j+10)*n*n*n)*(b^r * b^d * b^j * (b^j)^(n-1)) := Nat.mul_le_mul_right _ f
    _ = ((j+10)*n*b^d*b^j) * ((n*b^r)*(n*(b^j)^(n-1))) := by ring
    _ ≤ ((j+10)*n*b^d*b^j) * ((j*(b^r-1))*(j*(b^j-b^(r+6))^(n-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul g bulk)
    _ = _ := by unfold count; ring

lemma root (k : ℕ) (hk : 1024 ≤ k) :
    32 ≤ k.sqrt ∧ k.sqrt < k ∧ k ≤ k.sqrt*k.sqrt + 2*k.sqrt := by
  have A := Nat.sqrt_le k
  have B := Nat.lt_succ_sqrt k
  have h : 32 ≤ k.sqrt := by
    by_contra! h
    nlinarith
  exact ⟨h,by nlinarith,by nlinarith⟩

private lemma baseLoss (b m : ℕ) (hb : 3 ≤ b) (hm : m ≤ 101) :
    (b^10)^m ≤ 50 * (b^10 - b^7)^m := by
  have a : 27 * b^7 ≤ b^10 := by
    have hh : 27 ≤ b^3 := Nat.pow_le_pow_left hb 3
    exact (Nat.mul_le_mul_right (b^7) hh).trans_eq (pow_add b 3 7).symm
  have z : 26 * b^10 ≤ 27 * (b^10 - b^7) := by omega
  have C : 27^m ≤ 50 * 26^m := by
    have aux (l : ℕ) : 27^(101-l) ≤ 50 * 26^(101-l) := by
      induction l with
      | zero => decide
      | succ l ih =>
        by_cases h : 101 ≤ l
        · rw [Nat.sub_eq_zero_of_le (by omega : 101 ≤ l+1)]
          decide
        rw [show 101-l = (101-(l+1))+1 by omega, pow_succ, pow_succ] at ih
        omega
    simpa [Nat.sub_sub_self hm] using aux (101-m)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 26^m by positivity)
  calc
    _ = (26*b^10)^m := (mul_pow ..).symm
    _ ≤ (27*(b^10-b^7))^m := Nat.pow_le_pow_left z m
    _ = 27^m * (b^10-b^7)^m := mul_pow .. 
    _ ≤ (50*26^m)*(b^10-b^7)^m := Nat.mul_le_mul_right _ C
    _ = _ := by ring

lemma start (b k : ℕ) (hb : 3 ≤ b) (lo : 32 ≤ k) (hi : k < 1024) :
    let n := (k-2)/10
    let d := k-1-n*10
    0 < n ∧ 0 < d ∧ k = 1+d+n*10 ∧ face k ≤ 1+n*(1+5) ∧
    (k+10)*b^k ≤ 1275*b^10*count b 10 1 n d := by
  let n := (k-2)/10
  let d := k-1-n*10
  have hn : 3 ≤ n := by unfold n; omega
  have H : k = 1+d+n*10 := by unfold d n; omega
  refine ⟨by omega,by omega,H,by unfold face; omega,?_⟩
  have part : b^k = b * b^d * b^10 * (b^10)^(n-1) := by
    rw [← pow_mul,← pow_succ' b d,← pow_add,← pow_add]
    congr 1
    omega
  have x : (k+10) ≤ 17*n := by unfold n; omega
  have y : 2*b ≤ 3*(b-1) := by omega
  have z := baseLoss b (n-1) hb (by unfold n; omega)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  change 2*((k+10)*b^k) ≤ 2*(1275*b^10*count b 10 1 n d)
  rw [part]
  calc
    _ = ((k+10)*(2*b)*(b^10)^(n-1))*(b^d*b^10) := by ring
    _ ≤ (17*n*(3*(b-1))*(50*(b^10-b^7)^(n-1)))*(b^d*b^10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul x y) z)
    _ = _ := by unfold count; norm_num; ring

def exponent (b k : ℕ) : ℕ :=
  if _h : 1024 ≤ k then
    let j := k.sqrt
    exponent b j * count b j (j/4) (j-1) (k-(j-1)*j-j/4)
  else
    let n := (k-2)/10
    count b 10 1 n (k-1-n*10)
termination_by k
decreasing_by exact (root k _h).2.1

theorem rate (b k : ℕ) (hb : 3 ≤ b) (hk : 32 ≤ k) :
    (k+10)*b^k ≤ 1275*b^10 * exponent b k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [exponent]
    split <;> rename_i h
    · obtain ⟨hj,lt,up⟩ := root _ h
      have H := (params b (by omega) _ _ hj (Nat.sqrt_le k) up).2.2.2.2.2.2
      exact H.trans ((Nat.mul_le_mul_right _ (ih _ lt hj)).trans_eq (Nat.mul_assoc ..))
    · exact (start b k hb hk (by omega)).2.2.2.2

-- The exponent accounts for gain 8, i.e. three bits per copy.
theorem shifted (b k : ℕ) (hb : 3 ≤ b) (hk : 32 ≤ k) :
    (k+1)*b^(k+1) ≤ 425*b^11 * (3*exponent b k) := by
  rw [pow_succ, ← mul_assoc]
  calc
    _ ≤ ((k+10)*b^k)*b := by gcongr; omega
    _ ≤ (1275*b^10*exponent b k)*b := Nat.mul_le_mul_right _ (rate b k hb hk)
    _ = _ := by ring
#print axioms start
#print axioms params
#print axioms rate
#print axioms shifted

-- A context line is indexed by the varying digit. All other digits
-- have a fixed sum t. A chosen pair of colors isolates two positions.
theorem isolate {b : ℕ} (t x y z : ZMod b)
    (h : t+z = t+x ∨ t+z = t+y) : z=x ∨ z=y :=
  h.imp add_left_cancel add_left_cancel

-- Interface only. The hypothesis dense is precisely the unformalized
-- geometric step. S j s e means a seed with at least s free axes and
-- absolute gain 8^e. No actual S is supplied in this file.
theorem propagate (b : ℕ) (hb : 3 ≤ b) (S : ℕ → ℕ → ℕ → Prop)
    (seed : S 10 7 1)
    (dense : ∀ j s e r n d k t : ℕ, S j s e →
      0 < r → 0 < n → 0 < d → r+6 < j → r+6 ≤ s →
      k = r+d+n*j → t ≤ 1+n*(r+5) → S k t (e * count b j r n d))
    (k : ℕ) (hk : 32 ≤ k) : S k (face k) (exponent b k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [exponent]
    split <;> rename_i h
    · obtain ⟨hj,lt,up⟩ := root _ h
      obtain ⟨hr,hn,hd,hj',heq,hf,_⟩ := params b (by omega) _ _ hj (Nat.sqrt_le k) up
      exact dense _ _ _ _ _ _ _ _ (ih _ lt hj) hr hn hd hj' le_rfl heq hf
    · obtain ⟨hn,hd,heq,hf,_⟩ := start _ _ hb hk (by omega)
      simpa only [one_mul] using
        (dense 10 7 1 1 ((k-2)/10) (k-1-((k-2)/10)*10) k (face k)
          seed (by decide) hn hd (by decide) le_rfl heq hf)
#print axioms isolate
#print axioms propagate
end ReviewQ
