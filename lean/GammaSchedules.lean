import GammaLimit

/-!
# Comparing protected face schedules

A slowly growing face suffices for the first block. At later dimensions m
we maintain at least m/j + 3 protected axes, where j is the fixed starting
dimension. This eventually meets any sublinear target schedule.
-/

noncomputable section
namespace Gamma.Dense
open Filter Real

def scheduleRate (s : ℕ → ℕ) (k : ℕ) : ℝ := rateAt k (s k)

private lemma power_after_first {j m : ℕ} (hj : 32 ≤ j) (hm : j*j ≤ m) :
    m ≤ 2^(m/j) := by
  have aux (x : ℕ) (hx : 32 ≤ x) : (x+1)*x ≤ 2^x := by
    induction x, hx using Nat.le_induction with
    | base => decide
    | succ x hx ih => rw [pow_succ]; nlinarith
  have jp : 0 < j := by omega
  have le := (Nat.le_div_iff_mul_le jp).mpr hm
  calc
    m ≤ (m/j+1)*j := ((Nat.div_lt_iff_lt_mul jp).mp (Nat.lt_succ_self _)).le
    _ ≤ (m/j+1)*(m/j) := Nat.mul_le_mul_left _ le
    _ ≤ _ := aux _ (hj.trans le)

/-- One factor (2^r-1)/2^r suffices for the whole tail. -/
theorem sublinear_lift {j H r : ℕ} (hj : 32 ≤ j) (hr : 0 < r) (hu : r ≤ j/4)
    (seed : Seed j (r+3) H) (k : ℕ) (lo : j*j ≤ k) :
    ∃ N : ℕ, Seed k (k/j+3) (H^N) ∧
      (2^r-1)*((k+10)*2^k) ≤ 2^r*((j+10)*2^j*N) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases up : k ≤ j^4
    · have hbr : j/j ≤ r := by rw [Nat.div_self (by omega)]; omega
      refine protected_block hj lo up (by omega) hbr hr hu ?_ seed
      calc
        _ ≤ (2^r-1)*(j*2^r) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = _ := by ring
    have hroot : j*j ≤ k.sqrt := Nat.le_sqrt.mpr (by nlinarith only [up])
    obtain ⟨hm,lt,mup⟩ := root k (by nlinarith)
    have h4 : k ≤ k.sqrt^4 := by
      have h : 2*k.sqrt ≤ k.sqrt*k.sqrt := by nlinarith
      nlinarith [show 2 ≤ k.sqrt*k.sqrt by nlinarith]
    obtain ⟨N,prev,num⟩ := ih _ lt hroot
    obtain ⟨M,main,bound⟩ := protected_block_exact hm (Nat.sqrt_le k) h4
      (by omega) (by nlinarith) (power_after_first hj hroot) prev
    rw [← pow_mul] at main
    refine ⟨_,main,?_⟩
    calc
      _ ≤ (2^r-1)*((k.sqrt+10)*2^k.sqrt*M) := Nat.mul_le_mul_left _ bound
      _ = ((2^r-1)*((k.sqrt+10)*2^k.sqrt))*M := by ring
      _ ≤ (2^r*((j+10)*2^j*N))*M := Nat.mul_le_mul_right _ num
      _ = _ := by ring

private lemma bounded_above (s : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (scheduleRate s) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun k => rateAt_upper k (s k))

private lemma bounded_below (s : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (scheduleRate s) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun k => rateAt_nonneg k (s k))

private lemma sublinear_face {t : ℕ → ℕ}
    (ht : Tendsto (fun k => (t k : ℝ) / k) atTop (nhds 0)) {j : ℕ} (hj : 0 < j) :
    ∀ᶠ k in atTop, t k ≤ k/j + 3 := by
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually_lt_const (show (0:ℝ) < 1 / j by positivity)] with k hk h
  have l := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  rw [one_mul] at l
  have le : t k ≤ k/j := (Nat.le_div_iff_mul_le hj).mpr (by exact_mod_cast l.le)
  omega

private lemma seed_le_sublinear {t : ℕ → ℕ}
    (ht : Tendsto (fun k => (t k : ℝ) / k) atTop (nhds 0))
    {j H r : ℕ} (hj : 32 ≤ j) (hr : 0 < r) (hu : r ≤ j/4) (seed : Seed j (r+3) H) :
    (1 - (2^r : ℝ)⁻¹) * ((j:ℝ)/(j+10)) * (logb 2 H / ((j:ℝ)*2^j)) ≤
      liminf (scheduleRate t) atTop := by
  have jp : 0 < j := by omega
  apply le_liminf_of_le (bounded_above t).isCoboundedUnder_ge
  filter_upwards [sublinear_face ht jp, eventually_ge_atTop (j*j)] with k hf hk
  obtain ⟨N,lifted,bound⟩ := sublinear_lift hj hr hu seed k hk
  have kp : 0 < k := by nlinarith
  have num : ((2:ℝ)^r-1)*(((k:ℝ)+10)*2^k) ≤ 2^r*(((j:ℝ)+10)*2^j*N) := by
    have : 1 ≤ (2:ℕ)^r := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast bound
  apply le_trans _ (lifted.shrink hf).le_rateAt
  rw [Nat.cast_pow, logb_pow]
  calc
    _ = ((2^r-1)*logb 2 H) / (2^r*(((j:ℝ)+10)*2^j)) := by field_simp
    _ ≤ (N:ℝ) * logb 2 H / (((k:ℝ)+10)*2^k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right num (log_nat_nonneg H)]
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) (log_nat_nonneg _))
      (by positivity) (by gcongr; linarith)

/-- Every diverging schedule is bounded asymptotically by every sublinear
    schedule. No monotonicity of either schedule is assumed. -/
theorem schedule_comparison {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun k => (t k : ℝ) / k) atTop (nhds 0)) :
    limsup (scheduleRate s) atTop ≤ liminf (scheduleRate t) atTop := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  have hn : 0 ≤ liminf (scheduleRate t) atTop :=
    le_liminf_of_le (bounded_above t).isCoboundedUnder_ge
      (Eventually.of_forall fun k => rateAt_nonneg k (t k))
  -- Fix r first, then let the starting dimension j tend to infinity.
  have tr : Tendsto (fun r : ℕ => (1 - (2^r : ℝ)⁻¹)*x) atTop (nhds x) := by
    have a := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub a).mul_const x
  obtain ⟨r,hr,hx₁⟩ := ((eventually_gt_atTop 0).and (tr.eventually_const_lt hx)).exists
  have tj := ((tendsto_natCast_div_add_atTop (10:ℝ)).const_mul
    (1 - (2^r : ℝ)⁻¹)).mul_const x
  rw [mul_one] at tj
  apply hx'.not_ge
  apply limsup_le_of_le (bounded_below s).isCoboundedUnder_le
  filter_upwards [eventually_ge_atTop 32, eventually_ge_atTop (4*r),
    hs.eventually_ge_atTop (r+3), tj.eventually_const_lt hx₁] with j hj h4 hs' hlt
  change sSup (protectedScores j (s j)) ≤ x
  rcases (protectedScores j (s j)).eq_empty_or_nonempty with hempty|hne
  · rw [hempty, Real.sSup_empty]
    exact hn.trans hx.le
  apply csSup_le hne
  rintro _ ⟨H,seed,rfl⟩
  have cert := seed_le_sublinear ht hj hr (by omega) (seed.shrink hs')
  have hp : (0:ℝ) ≤ 1 - (2^r : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  by_contra! bigger
  exact hlt.not_ge ((mul_le_mul_of_nonneg_left bigger.le
    (mul_nonneg hp (by positivity))).trans cert)

/-- All diverging sublinear face schedules converge. -/
theorem sublinear_tendsto {s : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto (fun k => (s k : ℝ) / k) atTop (nhds 0)) :
    Tendsto (scheduleRate s) atTop (nhds (liminf (scheduleRate s) atTop)) :=
  tendsto_of_le_liminf_of_limsup_le le_rfl (schedule_comparison hs ht)
    (bounded_above s) (bounded_below s)

theorem sublinear_same_limit {s t : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hs' : Tendsto (fun k => (s k : ℝ) / k) atTop (nhds 0)) (ht : Tendsto t atTop atTop)
    (ht' : Tendsto (fun k => (t k : ℝ) / k) atTop (nhds 0)) :
    liminf (scheduleRate s) atTop = liminf (scheduleRate t) atTop := by
  have h₁ := schedule_comparison hs ht'
  have h₂ := schedule_comparison ht hs'
  rw [(sublinear_tendsto hs hs').limsup_eq] at h₁
  rw [(sublinear_tendsto ht ht').limsup_eq] at h₂
  exact le_antisymm h₁ h₂

theorem protectedConstant_le_sublinear {t : ℕ → ℕ}
    (ht : Tendsto (fun k => (t k : ℝ) / k) atTop (nhds 0)) :
    protectedConstant ≤ liminf (scheduleRate t) atTop := by
  have hf : Tendsto face atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (4*b)] with k hk
    unfold face
    omega
  rw [← protectedRate_tendsto.limsup_eq]
  exact schedule_comparison hf ht

/-- A concrete optimal schedule is the integer square root. -/
theorem sqrt_schedule_optimal :
    ∃ c : ℝ, protectedConstant ≤ c ∧
      Tendsto (scheduleRate Nat.sqrt) atTop (nhds c) ∧
      ∀ s : ℕ → ℕ, Tendsto s atTop atTop → limsup (scheduleRate s) atTop ≤ c := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b*b)] with k hk
    exact Nat.le_sqrt.mpr hk
  have ht : Tendsto (fun k : ℕ => (k.sqrt : ℝ) / k) atTop (nhds 0) := by
    have t := (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hs).inv_tendsto_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ t
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp := Nat.sqrt_pos.mpr hk
    change (k.sqrt : ℝ) / k ≤ (k.sqrt : ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.sqrt_le k
  exact ⟨_,protectedConstant_le_sublinear ht,sublinear_tendsto hs ht,
    fun _ h => schedule_comparison h ht⟩

open Finset Fiber75

/-- Both zero and one are possible gains on a fully protected face. -/
theorem full_seed (k H : ℕ) (hk : 0 < k) (hh : H ≤ 1) : Seed k k H := by
  classical
  let i : Fin k := ⟨0,hk⟩
  let a : Fin k → Bit := 0
  let b := Function.update a i 1
  have ne : a ≠ b := fun h => by simpa [a,b] using congrFun h i
  let v := fun x : Fin k → Bit => if x = a then (1:ℚ) else if x = b then (H:ℚ) else 0
  have va : v a = 1 := by simp [v]
  have vb : v b = H := by simp [v,ne.symm]
  refine ⟨Fin k → Bit,inferInstance,inferInstance,v,a,b,univ,(i,()),?_,?_,
    mem_univ _,ne,?_,va,vb,?_,?_⟩
  · change Fintype.card (Fin k × Unit) = k
    simp
  · change k ≤ (univ : Finset (Fin k × Unit)).card
    simp
  · rintro ⟨j,⟨⟩⟩ h
    change a j = b j
    exact (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _).symm
  · intro w hw wa
    funext x
    by_cases h : x = a
    · exact h.symm ▸ wa
    by_cases g : x = b
    · subst x
      rcases (show H = 0 ∨ H = 1 by omega) with hz|ho
      · exact hw.zero b (by simp [vb,hz])
      have edge : Edge a b := Edge.atSlot i (bitEdge _ _)
        (fun j hj => (Function.update_of_ne hj _ _).symm)
      exact (edge _ _ hw (by simp [va,vb,ho])).symm.trans wa
    exact hw.zero x (by simp [v,h,g])
  · intro x _ h g
    simp [v,h,g]

theorem full_zero_seed (k : ℕ) (hk : 0 < k) : Seed k k 0 :=
  full_seed k 0 hk (by decide)

private lemma row_abs_eq {X : Type} [Box X] {r : X → ℚ} (h : Row r)
    {a b : X} (ha : r a ≠ 0) (hb : r b ≠ 0) : |r a| = |r b| := by
  obtain ⟨f,hf,ef⟩ := h
  rw [ef] at ha hb
  rw [ef,ef,abs_prod,abs_prod]
  apply prod_congr rfl
  intro i hi
  have u := prod_ne_zero_iff.mp ha i hi
  have v := prod_ne_zero_iff.mp hb i hi
  have aux (g : Bit → ℚ) (hg : Valid g) (x y : Bit)
      (hx : g x ≠ 0) (hy : g y ≠ 0) : |g x| = |g y| := by
    rcases hg with h|h|h <;> fin_cases x <;> fin_cases y <;>
      simp_all only [Fin.zero_eta, Fin.mk_one, abs_eq_abs] <;> grind
  exact aux _ (hf i) _ _ u v

/-- With the whole cube protected, the support has at most two points.
    Rigidity forces any nonzero gain to be one. -/
theorem Seed.full_gain {k H : ℕ} (seed : Seed k k H) : H ≤ 1 := by
  classical
  obtain ⟨X,bx,fx,v,a,b,F,i,dim,size,_,ne,_,va,vb,rig,off⟩ := seed
  have hF : F = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (by omega))
  subst F
  by_contra! h
  have hH : (1:ℚ) < H := by exact_mod_cast h
  have keeps : Keeps v (Pi.single b 1) := by
    intro r hr eq
    have eq' : r a + r b * H = 0 := by
      have sub : ∑ x ∈ ({a,b} : Finset X), r x * v x = ∑ x, r x * v x := by
        apply sum_subset (subset_univ _)
        intro x _ hx
        simp at hx
        rw [off x (by simp) hx.1 hx.2, mul_zero]
      rw [← sub, sum_pair ne, va, vb, mul_one] at eq
      exact eq
    suffices h0 : r b = 0 by simp [Pi.single_apply, mul_ite, h0]
    by_contra nz
    have e : r a = -(r b * H) := eq_neg_of_add_eq_zero_left eq'
    have na : r a ≠ 0 := by rw [e]; exact neg_ne_zero.mpr (mul_ne_zero nz (by positivity))
    have same := row_abs_eq hr na nz
    rw [e, abs_neg, abs_mul, abs_of_nonneg (show (0:ℚ) ≤ H by positivity)] at same
    exact (lt_mul_of_one_lt_right (abs_pos.mpr nz) hH).ne same.symm
  have z := rig _ keeps (by simp [ne])
  simpa using congrFun z b

theorem full_rate_zero (k : ℕ) : rateAt k k = 0 := by
  refine le_antisymm ?_ (rateAt_nonneg k k)
  rcases (protectedScores k k).eq_empty_or_nonempty with hempty|hne
  · rw [rateAt, hempty, Real.sSup_empty]
  apply csSup_le hne
  rintro _ ⟨H,seed,rfl⟩
  have := seed.full_gain
  interval_cases H <;> simp

/-- A linear lower bound alone does not force convergence. -/
theorem linear_lower_counterexample :
    ∃ s : ℕ → ℕ, (∀ k, k ≤ 4*s k ∧ s k ≤ k) ∧
      ¬ ∃ c : ℝ, Tendsto (scheduleRate s) atTop (nhds c) := by
  let s (k : ℕ) := if k%2 = 0 then k else min k (face k)
  refine ⟨s,?_,?_⟩
  · intro k
    unfold s face
    split <;> omega
  rintro ⟨c,hc⟩
  have ev : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  have od : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have zero : Tendsto (scheduleRate s ∘ fun n => 2*n) atTop (nhds 0) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by simp [scheduleRate,s,full_rate_zero]
  have pos : Tendsto (scheduleRate s ∘ fun n => 2*n+1) atTop (nhds protectedConstant) := by
    apply (protectedRate_tendsto.comp od).congr'
    filter_upwards [eventually_ge_atTop 32] with n hn
    have e : s (2*n+1) = face (2*n+1) := by unfold s face; split <;> omega
    simp only [Function.comp_apply, scheduleRate, e, protectedRate]
  have he := (tendsto_nhds_unique zero (hc.comp ev)).trans (tendsto_nhds_unique (hc.comp od) pos)
  linarith [protectedConstant_lower]

#check schedule_comparison
#check sqrt_schedule_optimal
#check linear_lower_counterexample
#print axioms sublinear_lift
#print axioms schedule_comparison
#print axioms sublinear_tendsto
#print axioms sublinear_same_limit
#print axioms protectedConstant_le_sublinear
#print axioms sqrt_schedule_optimal
#print axioms full_seed
#print axioms full_zero_seed
#print axioms Seed.full_gain
#print axioms linear_lower_counterexample

end Gamma.Dense
