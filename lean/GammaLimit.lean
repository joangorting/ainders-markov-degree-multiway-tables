import GammaCorollaries

/-!
# A limit for the best protected gain

The input face has dimension at least `face j = j/4 + 3`. A single application
of `step` covers the entire interval from `j²` to `j⁴`. The usual square-root
recursion then covers the tail. Both preserve the lower bound on log gain
divided by `(k+10) * 2^k`, so the limit is a supremum of finite certificates.
-/

noncomputable section
namespace Gamma.Dense

private lemma block_size (j : ℕ) (hj : 32 ≤ j) :
    j^4 * 2^(j/4+3) ≤ 2^j := by
  have aux (r : ℕ) (hr : 8 ≤ r) : (4*r+3)^4 * 8 ≤ 8^r := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      rw [pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right 8 ih)
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hr
      rw [hv]
      ring_nf
      gcongr <;> omega
  let r := j/4
  have hr : 8 ≤ r := by unfold r; omega
  calc
    _ ≤ (4*r+3)^4 * 2^(r+3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold r; omega) _)
    _ = (4*r+3)^4 * 8 * 2^r := by rw [pow_add]; ring
    _ ≤ 8^r * 2^r := Nat.mul_le_mul_right _ (aux r hr)
    _ = 2^(3*r+r) := by rw [pow_add, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold r; omega)

/-- Integer Bernoulli bound with enough room for up to j³ blocks. -/
private lemma block_loss (j p q m : ℕ) (hj : 0 < j) (hp : j^4*p ≤ q) (hm : m ≤ j^3) :
    (j-1)*q^m ≤ j*(q-p)^m := by
  have pq : p ≤ q := le_trans (Nat.le_mul_of_pos_left p (by positivity)) hp
  have aux (l : ℕ) : j^4*q^l ≤ j^4*(q-p)^l + l*q^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h := Nat.mul_le_mul_right q ih
      have g : (j^4*p)*(q-p)^l ≤ q*q^l :=
        Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      rw [pow_succ q l, pow_succ (q-p) l]
      nlinarith only [h, g, congrArg (fun z => j^4*(q-p)^l*z) (Nat.sub_add_cancel pq)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j^3 by positivity)
  have e : j = j-1+1 := by omega
  nlinarith only [aux m, Nat.mul_le_mul_right (q^m) hm,
    congrArg (fun z => j^3*z*q^m) e]

/-- Divide k-r-1 by j. The extra 1 prevents a zero value of d. -/
private lemma block_params (j k r b : ℕ) (hj : 32 ≤ j) (lo : j*j ≤ k) (up : k ≤ j^4)
    (hb : 4 ≤ b) (hbr : j/b ≤ r) (hu : r ≤ j/4) :
    ∃ n d : ℕ, 0 < n ∧ 0 < d ∧ d ≤ j ∧ j ≤ n+1 ∧ n ≤ j^3 ∧
      k = r+d+n*j ∧ k/b+3 ≤ 1+n*(r+2) := by
  let a := k-r-1
  let n := a/j
  let d := a%j+1
  have jp : 0 < j := by omega
  have hr : r < j := by omega
  have ak : a+r+1 = k := by
    have : j ≤ k := (Nat.le_mul_of_pos_left j jp).trans lo
    unfold a
    omega
  have hd : d ≤ j := Nat.mod_lt a jp
  have K : k = r+d+n*j := by
    rw [Nat.mul_comm n]
    unfold n d
    have := Nat.div_add_mod a j
    omega
  have low : j ≤ n+1 := by
    by_contra! h
    have := Nat.mul_le_mul_right j (show n+2 ≤ j by omega)
    rw [Nat.add_mul] at this
    omega
  have high : n ≤ j^3 := by
    apply Nat.le_of_mul_le_mul_right _ jp
    rw [← pow_succ]
    change n*j ≤ j^4
    omega
  refine ⟨n,d,by omega,by unfold d; omega,hd,low,high,K,?_⟩
  have bp : 0 < b := by omega
  have jbound := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_of_le hbr)
  have G := Nat.mul_le_mul_left n jbound.le
  have slack : 2*b + 4*n ≤ b*n + 8 := by
    nlinarith only [hb, show 2 ≤ n by omega]
  apply Nat.le_of_mul_le_mul_left _ bp
  nlinarith only [G, slack, low, hd, hr, K, hj, Nat.mul_div_le k b]

private lemma overhead (j n k : ℕ) (hj : 32 ≤ j) (hk : k+10 ≤ (j+3)*n) :
    (k+10)*j^2 ≤ (j+10)*n*(j-1)*(j-1) := by
  have h : (j+3)*j^2 ≤ (j+10)*(j-1)*(j-1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hj
    rw [hv, show 32+v-1 = 31+v by omega]
    ring_nf
    gcongr <;> omega
  calc
    _ ≤ (j+3)*n*j^2 := Nat.mul_le_mul_right _ hk
    _ = (j+3)*j^2*n := by ring
    _ ≤ (j+10)*(j-1)*(j-1)*n := Nat.mul_le_mul_right _ h
    _ = _ := by ring

private lemma block_count (j k r n d A B : ℕ) (hj : 32 ≤ j) (hd : d ≤ j)
    (low : j ≤ n+1) (high : n ≤ j^3) (K : k = r+d+n*j) (hu : r ≤ j/4)
    (g : A*((j-1)*2^r) ≤ B*(j*(2^r-1))) :
    A*((k+10)*2^k) ≤ B*((j+10)*2^j*count j r n d) := by
  have hr : r < j := by omega
  have f := overhead j n k hj (by rw [Nat.add_mul, Nat.mul_comm j n]; omega)
  have size : j^4*2^(r+3) ≤ 2^j :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right hu 3))) (block_size j hj)
  have b : (j-1) * (2^j)^(n-1) ≤ j*(2^j-2^(r+3))^(n-1) :=
    block_loss _ _ _ _ (by omega) size (by omega)
  have part : 2^k = 2^r * 2^d * 2^j * (2^j)^(n-1) := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    have pred : n-1+1=n := by omega
    nlinarith only [K, congrArg (fun x => j*x) pred]
  have jp : 0 < j := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < j^2 by positivity)
  rw [part]
  calc
    _ = ((k+10)*j^2)*(A * 2^r * 2^d * 2^j * (2^j)^(n-1)) := by ring
    _ ≤ ((j+10)*n*(j-1)*(j-1))*(A * 2^r * 2^d * 2^j * (2^j)^(n-1)) :=
      Nat.mul_le_mul_right _ f
    _ = ((j+10)*n*2^d*2^j) * ((A*((j-1)*2^r))*((j-1)*(2^j)^(n-1))) := by ring
    _ ≤ ((j+10)*n*2^d*2^j) * ((B*(j*(2^r-1)))*(j*(2^j-2^(r+3))^(n-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul g b)
    _ = _ := by unfold count; ring

/-- For B > 0 a block preserves a fraction A/B of the adjusted rate.
    The quarter schedule takes A = B = 1. Smaller initial faces can
    use A/B = 1 - 2⁻ʳ. -/
theorem protected_block {j k r b H A B : ℕ} (hj : 32 ≤ j) (lo : j*j ≤ k) (up : k ≤ j^4)
    (hb : 4 ≤ b) (hbr : j/b ≤ r) (hr : 0 < r) (hu : r ≤ j/4)
    (g : A*((j-1)*2^r) ≤ B*(j*(2^r-1))) (seed : Seed j (r+3) H) :
    ∃ N : ℕ, Seed k (k/b+3) (H^N) ∧ A*((k+10)*2^k) ≤ B*((j+10)*2^j*N) := by
  obtain ⟨n,d,hn,hd,hdj,low,high,dim,hf⟩ := block_params j k r b hj lo up hb hbr hu
  have main := (step j r d n H hr hd hn (by omega) seed).shrink hf
  rw [← dim] at main
  exact ⟨_, main, block_count j k r n d A B hj hdj low high dim hu g⟩

theorem protected_block_exact {j k b H : ℕ} (hj : 32 ≤ j) (lo : j*j ≤ k) (up : k ≤ j^4)
    (hb : 4 ≤ b) (hbj : b ≤ j) (L : j ≤ 2^(j/b)) (seed : Seed j (j/b+3) H) :
    ∃ N : ℕ, Seed k (k/b+3) (H^N) ∧ (k+10)*2^k ≤ (j+10)*2^j*N := by
  let r := j/b
  change j ≤ 2^r at L
  have g : 1*((j-1)*2^r) ≤ 1*(j*(2^r-1)) := by
    have e : 2^r-1+1 = 2^r := by omega
    have a : j-1+1 = j := by omega
    nlinarith only [L, congrArg (fun x => j*x) e, congrArg (fun x => x*2^r) a]
  simpa only [one_mul] using protected_block hj lo up hb le_rfl (Nat.div_pos hbj (by omega))
    (Nat.div_le_div_left hb (by decide)) g seed

open private Gamma.Dense.exp4 from GammaRecurrence in
/-- Uniform lifting of an arbitrary seed, with no restriction on the gain. -/
theorem protected_lift {j H : ℕ} (hj : 32 ≤ j) (seed : Seed j (face j) H)
    (k : ℕ) (lo : j*j ≤ k) :
    ∃ N : ℕ, Seed k (face k) (H^N) ∧ (k+10)*2^k ≤ (j+10)*2^j*N := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases up : k ≤ j^4
    · have L : j ≤ 2^(j/4) :=
        le_trans (show j ≤ 4*(j/4)+3 by omega) (Gamma.Dense.exp4 _ (by omega))
      exact protected_block_exact hj lo up le_rfl (by omega) L seed
    have hroot : j*j ≤ k.sqrt := Nat.le_sqrt.mpr (by nlinarith only [up])
    obtain ⟨hm,lt,mup⟩ := root k (by nlinarith)
    obtain ⟨hr,hn,hd,hm',dim,hf,bound⟩ := params k k.sqrt hm (Nat.sqrt_le k) mup
    obtain ⟨N,prev,num⟩ := ih _ lt hroot
    have main := (step _ _ _ _ _ hr hd hn hm' prev).shrink hf
    rw [← dim, ← pow_mul] at main
    exact ⟨_, main, bound.trans ((Nat.mul_le_mul_right _ num).trans_eq (Nat.mul_assoc ..))⟩

open Filter Real GammaCorollaries

/-- All scores for a required protected face dimension s. -/
def protectedScores (k s : ℕ) : Set ℝ :=
  {x | ∃ H : ℕ, Seed k s H ∧ x = logb 2 H / ((k : ℝ) * 2^k)}

def rateAt (k s : ℕ) : ℝ := sSup (protectedScores k s)

/-- The quarter-face schedule used in GammaRecurrence. -/
def protectedRate (k : ℕ) : ℝ := rateAt k (face k)

theorem Seed.le_chi {k s H : ℕ} (h : Seed k s H) : (H : ℝ) ≤ chi_cube k := by
  obtain ⟨M,a,b,hM,hu,hab⟩ := seed_inverse h
  have he : |(M⁻¹ a b : ℝ)| = (H : ℝ) := by exact_mod_cast hab
  exact he.ge.trans (rat_entry_le_chi hM hu a b)

theorem protectedScores_finite (k s : ℕ) : (protectedScores k s).Finite := by
  apply ((Set.finite_Iic (SmithMarkov.cap k)).image
    (fun H : ℕ => logb 2 H / ((k : ℝ) * 2^k))).subset
  rintro _ ⟨H,seed,rfl⟩
  have h : H ≤ SmithMarkov.cap k := by exact_mod_cast seed.le_chi.trans (chi_upper k)
  exact ⟨H,h,rfl⟩

theorem protectedRate_attained (k : ℕ) (hk : 32 ≤ k) :
    ∃ H : ℕ, Seed k (face k) H ∧ protectedRate k = logb 2 H / ((k : ℝ) * 2^k) := by
  have h : (protectedScores k (face k)).Nonempty :=
    ⟨_,8,Eight.padded k (face k) (by omega) (by unfold face; omega),rfl⟩
  exact h.csSup_mem (protectedScores_finite k _)

theorem Seed.le_rateAt {k s H : ℕ} (seed : Seed k s H) :
    logb 2 H / ((k : ℝ) * 2^k) ≤ rateAt k s :=
  le_csSup (protectedScores_finite k s).bddAbove ⟨H,seed,rfl⟩

-- The seed definition alone does not impose H > 0. Real.logb 2 0 = 0.
lemma log_nat_nonneg (H : ℕ) : 0 ≤ logb 2 H := by
  rcases H with _ | H
  · simp
  exact logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos H)

theorem rateAt_nonneg (k s : ℕ) : 0 ≤ rateAt k s := by
  apply Real.sSup_nonneg
  rintro _ ⟨H,_,rfl⟩
  exact div_nonneg (log_nat_nonneg _) (by positivity)

theorem rateAt_le_chi (k s : ℕ) :
    rateAt k s ≤ logb 2 (chi_cube k) / ((k : ℝ) * 2^k) := by
  have hχ := logb_nonneg (by norm_num : (1:ℝ) < 2) (chi_ge_one k)
  unfold rateAt
  rcases (protectedScores k s).eq_empty_or_nonempty with h|h
  · rw [h, Real.sSup_empty]
    positivity
  apply csSup_le h
  rintro _ ⟨H,seed,rfl⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases H with _ | H
  · simpa using hχ
  exact logb_le_logb_of_le (by norm_num) (by positivity) seed.le_chi

theorem rateAt_upper (k s : ℕ) :
    rateAt k s ≤ logb 2 (4/3) / 4 := by
  refine (rateAt_le_chi k _).trans ?_
  rcases eq_zero_or_pos k with h|h
  · have := logb_nonneg (by norm_num : (1:ℝ) < 2) (by norm_num : (1:ℝ) ≤ 4/3)
    rw [h, Nat.cast_zero, zero_mul, div_zero]
    positivity
  rw [div_le_iff₀ (by positivity), ← mul_assoc]
  exact log_le_of_cap (zero_le_one.trans (chi_ge_one k)) (chi_upper k)

/-- The adjusted rate is preserved under every sufficiently long lift. -/
def adjustedRate (k : ℕ) : ℝ := protectedRate k * ((k : ℝ) / (k+10))

private lemma adjusted_eq {k H : ℕ} (hk : 0 < k)
    (h : protectedRate k = logb 2 H / ((k : ℝ) * 2^k)) :
    adjustedRate k = logb 2 H / (((k : ℝ)+10) * 2^k) := by
  unfold adjustedRate
  rw [h]
  field_simp

theorem Seed.le_adjustedRate {k H : ℕ} (seed : Seed k (face k) H) (hk : 0 < k) :
    logb 2 H / (((k : ℝ)+10) * 2^k) ≤ adjustedRate k := by
  calc
    _ = logb 2 H / ((k : ℝ) * 2^k) * ((k : ℝ) / (k+10)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right seed.le_rateAt (by positivity)

theorem adjustedRate_le (k : ℕ) : adjustedRate k ≤ protectedRate k :=
  mul_le_of_le_one_right (rateAt_nonneg k _)
    ((div_le_one (by positivity)).mpr (by linarith))

theorem adjustedRate_lift {j k : ℕ} (hj : 32 ≤ j) (lo : j*j ≤ k) :
    adjustedRate j ≤ adjustedRate k := by
  obtain ⟨H,seed,eq⟩ := protectedRate_attained j hj
  obtain ⟨N,lifted,bound⟩ := protected_lift hj seed k lo
  rw [adjusted_eq (by omega) eq]
  apply le_trans _ (lifted.le_adjustedRate (by nlinarith))
  rw [Nat.cast_pow, logb_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have b : ((k:ℝ)+10)*2^k ≤ ((j:ℝ)+10)*2^j*N := by exact_mod_cast bound
  calc
    _ ≤ logb 2 H * (((j:ℝ)+10)*2^j*N) := mul_le_mul_of_nonneg_left b (log_nat_nonneg _)
    _ = _ := by ring

/-- The limit as a supremum of finite-dimensional lower certificates. -/
def protectedConstant : ℝ := sSup (adjustedRate '' Set.Ici 32)

private lemma certificates_nonempty : (adjustedRate '' Set.Ici 32).Nonempty :=
  ⟨_,32,by simp,rfl⟩

private lemma certificates_upper :
    logb 2 (4/3) / 4 ∈ upperBounds (adjustedRate '' Set.Ici 32) := by
  rintro _ ⟨k,_,rfl⟩
  exact (adjustedRate_le k).trans (rateAt_upper k _)

theorem adjustedRate_le_constant {j : ℕ} (hj : 32 ≤ j) :
    adjustedRate j ≤ protectedConstant :=
  le_csSup ⟨_,certificates_upper⟩ ⟨j,hj,rfl⟩

theorem protectedConstant_upper : protectedConstant ≤ logb 2 (4/3) / 4 :=
  csSup_le certificates_nonempty (fun _ hx => certificates_upper hx)

theorem adjustedRate_tendsto : Tendsto adjustedRate atTop (nhds protectedConstant) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨_,⟨j,hj,rfl⟩,h⟩ := exists_lt_of_lt_csSup certificates_nonempty ha
    filter_upwards [eventually_ge_atTop (j*j)] with k hk
    exact h.trans_le (adjustedRate_lift hj hk)
  · intro b hb
    filter_upwards [eventually_ge_atTop 32] with k hk
    exact (adjustedRate_le_constant hk).trans_lt hb

theorem protectedRate_tendsto : Tendsto protectedRate atTop (nhds protectedConstant) := by
  have t := adjustedRate_tendsto.div (tendsto_natCast_div_add_atTop (10:ℝ)) one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact mul_div_cancel_right₀ _ (show (k : ℝ) / (k+10) ≠ 0 by positivity)

private lemma eight_certificate {k e : ℕ} (hk : 0 < k) (s : Seed k (face k) (8^e))
    {a b : ℕ} (hb : 0 < b) (h : a*((k+10)*2^k) ≤ (3*e)*b) :
    (a : ℝ) / b ≤ adjustedRate k := by
  apply le_trans _ (s.le_adjustedRate hk)
  rw [Nat.cast_pow, show ((8 : ℕ) : ℝ) = 2^3 by norm_num, ← pow_mul, logb_pow,
    logb_self_eq_one (by norm_num), mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem protectedRate_lower (k : ℕ) (hk : 32 ≤ k) : 3 / 5300 ≤ protectedRate k := by
  obtain ⟨e,seed,bound⟩ := ExternalEight.eight_seed k hk
  have num : 3*((k+10)*2^k) ≤ (3*e)*5300 := by
    exact (Nat.mul_le_mul_left 3 bound).trans_eq (by ring)
  exact_mod_cast (eight_certificate (by omega) seed (by decide) num).trans (adjustedRate_le k)

/-- Omitting zero gains gives exactly the same rate throughout the tail. -/
theorem protectedRate_positive_gains (k : ℕ) (hk : 32 ≤ k) :
    protectedRate k = sSup {x | ∃ H : ℕ, 0 < H ∧ Seed k (face k) H ∧
      x = logb 2 H / ((k : ℝ) * 2^k)} := by
  let S : Set ℝ := {x | ∃ H : ℕ, 0 < H ∧ Seed k (face k) H ∧
    x = logb 2 H / ((k : ℝ) * 2^k)}
  have sub : S ⊆ protectedScores k (face k) := by
    rintro _ ⟨H,_,h,rfl⟩
    exact ⟨H,h,rfl⟩
  obtain ⟨H,seed,eq⟩ := protectedRate_attained k hk
  have pos : 0 < H := by
    by_contra! h
    have low := protectedRate_lower k hk
    rw [eq, show H = 0 by omega] at low
    norm_num at low
  have mem : protectedRate k ∈ S := ⟨H,pos,seed,eq⟩
  exact le_antisymm (le_csSup ((protectedScores_finite k _).subset sub).bddAbove mem)
    (csSup_le ⟨_,mem⟩ fun _ hx => le_csSup (protectedScores_finite k _).bddAbove (sub hx))

/-- The known gain-8 seed gives a stronger asymptotic certificate via
    dimensions 7, 23 and 1480. Both applications have d = 1. -/
theorem protectedConstant_lower : 1 / 879 ≤ protectedConstant := by
  have small := Eight.padded 7 4 (by decide) (by decide)
  have mid := step 7 1 1 3 8 (by decide) (by decide) (by decide) (by decide) small
  have full := step 23 7 1 64 _ (by decide) (by decide) (by decide) (by decide) mid
  let e := count 7 1 3 1 * count 23 7 64 1
  have seed : Seed 1480 (face 1480) (8^e) := by
    rw [← pow_mul] at full
    exact full.shrink (by decide)
  have num : 1*((1480+10)*2^1480) ≤ (3*e)*879 := by decide +kernel
  exact_mod_cast (eight_certificate (by decide) seed (by decide) num).trans
    (adjustedRate_le_constant (by decide))

theorem protected_limit_exists :
    ∃ c : ℝ, 3 / 5300 ≤ c ∧ c ≤ Real.logb 2 (4 / 3) / 4 ∧
      Filter.Tendsto protectedRate Filter.atTop (nhds c) :=
  ⟨protectedConstant, le_trans (by norm_num) protectedConstant_lower,
    protectedConstant_upper, protectedRate_tendsto⟩

theorem protected_chi_cube :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      protectedConstant - ε ≤ logb 2 (chi_cube k) / ((k : ℝ) * 2^k) := by
  intro ε hε
  filter_upwards [protectedRate_tendsto.eventually_const_le (sub_lt_self _ hε)] with k hk
  exact hk.trans (rateAt_le_chi k _)

theorem protected_kappaW_star :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      protectedConstant - ε ≤ logb 2 (kappaW_star k) / ((k : ℝ) * 2^k) := by
  simpa only [kappaW_star_eq_chi_cube] using protected_chi_cube

/-- Transferring a k-axis seed costs one dimension for the degree bound. -/
theorem rateAt_le_degree (k s : ℕ) (hp : 0 < k) :
    rateAt k s * ((k : ℝ) / (k+1)) / 2 ≤
      logb 2 (Fiber75.minDegCap (k+1)) / (((k+1 : ℕ) : ℝ) * 2^(k+1)) := by
  unfold rateAt
  rcases (protectedScores k s).eq_empty_or_nonempty with h|h
  · rw [h, Real.sSup_empty, zero_mul, zero_div]
    exact div_nonneg (log_nat_nonneg _) (by positivity)
  obtain ⟨H,seed,eq⟩ := h.csSup_mem (protectedScores_finite k s)
  have bound : logb 2 H ≤ logb 2 (Fiber75.minDegCap (k+1)) := by
    rcases H with _ | H
    · simpa using log_nat_nonneg (Fiber75.minDegCap (k+1))
    exact logb_le_logb_of_le (by norm_num) (by positivity)
      (by exact_mod_cast seed.force hp _ Bridge79.reference)
  calc
    _ = logb 2 H / (((k+1 : ℕ) : ℝ) * 2^(k+1)) := by
      rw [eq, Nat.cast_succ, pow_succ]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right bound (by positivity)

theorem protected_minDegCap :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      protectedConstant / 2 - ε ≤ logb 2 (Fiber75.minDegCap k) / ((k : ℝ) * 2^k) := by
  intro ε hε
  have t := (protectedRate_tendsto.mul (tendsto_natCast_div_add_atTop (1:ℝ))).div_const 2
  rw [mul_one] at t
  obtain ⟨K,hK⟩ := eventually_atTop.mp (t.eventually_const_le (sub_lt_self _ hε))
  filter_upwards [eventually_ge_atTop (K+33)] with m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact (hK k (by omega)).trans (rateAt_le_degree k _ (by omega))

/-- The three liminf bounds hold for any convergent protected schedule. -/
theorem rate_liminfs {s : ℕ → ℕ} {c : ℝ}
    (h : Tendsto (fun k => rateAt k (s k)) atTop (nhds c)) :
    c ≤ liminf (fun k : ℕ => logb 2 (chi_cube k) / ((k : ℝ) * 2^k)) atTop ∧
    c ≤ liminf (fun k : ℕ => logb 2 (kappaW_star k) / ((k : ℝ) * 2^k)) atTop ∧
    c/2 ≤ liminf (fun k : ℕ => logb 2 (Fiber75.minDegCap k) / ((k : ℝ) * 2^k)) atTop := by
  have chi : c ≤ liminf (fun k : ℕ => logb 2 (chi_cube k) / ((k : ℝ) * 2^k)) atTop := by
    rw [← h.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun k => rateAt_le_chi k (s k))
      h.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_eventually_le _ (x := logb 2 (4/3) / 4) ?_)
    filter_upwards [eventually_ge_atTop 32] with k hk
    exact (chi_cube_interval k hk).2
  refine ⟨chi, by simpa only [kappaW_star_eq_chi_cube] using chi, ?_⟩
  have t := (h.mul (tendsto_natCast_div_add_atTop (1:ℝ))).div_const 2
  rw [mul_one] at t
  rw [← t.liminf_eq, ← liminf_nat_add (fun k : ℕ =>
    logb 2 (Fiber75.minDegCap k) / ((k : ℝ) * 2^k)) 1]
  refine liminf_le_liminf ?_ t.isBoundedUnder_ge (isCoboundedUnder_ge_of_eventually_le _
    (x := logb 2 (4/3) / 4 + logb 2 6) ?_)
  · filter_upwards [eventually_gt_atTop 0] with k hk
    exact rateAt_le_degree k (s k) hk
  · filter_upwards [eventually_ge_atTop 32] with k hk
    exact (ExternalEight.interval (k+1) (by omega)).2.trans (add_le_add_right
      (div_le_self (logb_nonneg (by norm_num) (by norm_num)) (one_le_pow₀ (by norm_num))) _)

#check protected_limit_exists
#check protectedRate_tendsto
#check protectedConstant_lower
#check protected_chi_cube
#check protected_kappaW_star
#check protected_minDegCap
#check rate_liminfs
#print axioms protectedRate_positive_gains
#print axioms rate_liminfs
#print axioms protected_lift
#print axioms adjustedRate_lift
#print axioms protectedRate_tendsto
#print axioms protectedConstant_lower
#print axioms protected_limit_exists
#print axioms protected_chi_cube
#print axioms protected_kappaW_star
#print axioms protected_minDegCap

end Gamma.Dense
