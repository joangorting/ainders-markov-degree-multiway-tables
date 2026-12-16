import Bridge79
/- Adapted from FiberCert UpperBound75 (MIT, see FIBERCERT_LICENSE).
   Regenerate with scripts/derive_transfer.py. The row-minor estimate is now
   a hypothesis, carried through every step of the conformal path proof. -/
namespace CircuitTransfer
open Fiber75

def MinorCap (n C : ℕ) : Prop :=
  ∀ {d : ℕ} (e : Fin d ≃ Bin n) (x : Fin d → X n),
    |(Matrix.of fun i j => Bmat n (x i) (e j)).det| ≤ (C : ℤ)

private lemma binFactor_line_sum (b : Fin 2) :
    binFactor 0 b + binFactor 1 b + binFactor 2 b = 0 := by
  fin_cases b <;> decide

private lemma binFactor_bin (a b : Fin 2) :
    binFactor ⟨a.val, by omega⟩ b = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma Bmat_line_zero {n : ℕ} (i : Fin n) (x : X n) (b : Bin n) :
    Bmat n (Function.update x i 0) b +
    Bmat n (Function.update x i 1) b +
    Bmat n (Function.update x i 2) b = 0 := by
  have hfac : ∀ c : T, Bmat n (Function.update x i c) b =
      binFactor c (b i) * ∏ j ∈ Finset.univ.erase i, binFactor (x j) (b j) := by
    intro c
    unfold Bmat
    rw [← Finset.mul_prod_erase Finset.univ (fun j => binFactor (Function.update x i c j) (b j))
      (Finset.mem_univ i), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfac 0, hfac 1, hfac 2, ← add_mul, ← add_mul, binFactor_line_sum, zero_mul]

lemma Bmat_bin {n : ℕ} (a b : Bin n) :
    Bmat n (binToX a) b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte, Bmat, binToX]
    exact Finset.prod_eq_one (fun i _ => by simp [binFactor_bin])
  · simp only [h, ↓reduceIte, Bmat, binToX]
    have hne : ∃ i, a i ≠ b i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [binFactor_bin, hi]

private lemma kerR_cast_rat {n : ℕ} {a : Tab n} (ha : ker a) :
    kerR (fun x => (a x : ℚ)) := by
  intro i x
  have h := ha i x
  unfold line at h
  have hcast := congr_arg (Int.cast (R := ℚ)) h
  simpa using hcast

/-- Every zero-line vector over a commutative ring is the `Bmat`-lift of its binary entries. -/
lemma kerR_eq_Bmat {R : Type*} [CommRing R] {n : ℕ} {a : X n → R} (ha : kerR a) :
    ∀ x : X n, a x = ∑ b : Bin n, (Bmat n x b : R) * a (binToX b) := by
  suffices h : ∀ k (x : X n), (Finset.univ.filter (fun i : Fin n => x i = 2)).card = k →
      a x = ∑ b : Bin n, (Bmat n x b : R) * a (binToX b) by
    intro x
    exact h _ x rfl
  intro k
  induction k with
  | zero =>
    intro x hx
    have hno2 : ∀ i, x i ≠ 2 := by
      intro i hi
      have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = 2) := by simp [hi]
      rw [Finset.card_eq_zero.mp hx] at hmem
      exact Finset.notMem_empty i hmem
    let b0 : Bin n := fun i => ⟨(x i).val, by
      have hlt := (x i).isLt
      have hne := hno2 i
      have hval : (x i).val ≠ 2 := fun hv => hne (Fin.ext hv)
      omega⟩
    have hxb : x = binToX b0 := by
      funext i
      exact Fin.ext rfl
    rw [hxb]
    simp [Bmat_bin]
  | succ k ih =>
    intro x hx
    have hne : (Finset.univ.filter (fun i : Fin n => x i = 2)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨i, hi⟩
    have hxi : x i = 2 := (Finset.mem_filter.mp hi).2
    have hupd : Function.update x i 2 = x := Function.update_eq_self_iff.mpr hxi.symm
    have hcard : ∀ c : T, c ≠ 2 →
        (Finset.univ.filter (fun j : Fin n => Function.update x i c j = 2)).card = k := by
      intro c hc
      have heq : Finset.univ.filter (fun j : Fin n => Function.update x i c j = 2) =
          (Finset.univ.filter (fun j : Fin n => x j = 2)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji
          simp [hc]
        · simp [hji]
      rw [heq, Finset.card_erase_of_mem hi, hx]
      omega
    have h0 := ih (Function.update x i 0) (hcard 0 (by decide))
    have h1 := ih (Function.update x i 1) (hcard 1 (by decide))
    have hlin : a (Function.update x i 0) + a (Function.update x i 1) + a x = 0 := by
      have h := ha i x
      rwa [hupd] at h
    have hax : a x = -(a (Function.update x i 0) + a (Function.update x i 1)) := by
      linear_combination hlin
    rw [hax, h0, h1, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have hB : Bmat n (Function.update x i 0) b + Bmat n (Function.update x i 1) b + Bmat n x b = 0 := by
      have h := Bmat_line_zero i x b
      rwa [hupd] at h
    have hBR : (Bmat n (Function.update x i 0) b : R) + (Bmat n (Function.update x i 1) b : R) +
        (Bmat n x b : R) = 0 := by
      have hc := congr_arg (Int.cast (R := R)) hB
      simpa using hc
    linear_combination -hBR * a (binToX b)

lemma Bmat_lift_kerR {R : Type*} [CommRing R] {n : ℕ} (y : Bin n → R) :
    kerR (fun x => ∑ b : Bin n, (Bmat n x b : R) * y b) := by
  intro i x
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  have hB : (Bmat n (Function.update x i 0) b : R) +
      (Bmat n (Function.update x i 1) b : R) +
      (Bmat n (Function.update x i 2) b : R) = 0 := by
    have hc := congr_arg (Int.cast (R := R)) (Bmat_line_zero i x b)
    simpa using hc
  linear_combination hB * y b
private lemma conformal_refl {n : ℕ} (z : X n → ℚ) : conformal z z :=
  ⟨fun _ h => h, fun x => mul_self_nonneg (z x)⟩

private lemma conformal_trans {n : ℕ} {u w z : X n → ℚ}
    (huw : conformal u w) (hwz : conformal w z) : conformal u z := by
  refine ⟨fun x hz => huw.1 x (hwz.1 x hz), fun x => ?_⟩
  by_cases hw : w x = 0
  · simp [huw.1 x hw]
  · have h1 := huw.2 x
    have h2 := hwz.2 x
    have hsq : 0 < w x * w x := mul_self_pos.mpr hw
    have hprod : 0 ≤ (u x * z x) * (w x * w x) := by
      have : (u x * z x) * (w x * w x) = (u x * w x) * (w x * z x) := by ring
      rw [this]
      exact mul_nonneg h1 h2
    exact nonneg_of_mul_nonneg_left hprod hsq

private lemma supp_nonempty_of_ne_zero {n : ℕ} {w : X n → ℚ} (hw : w ≠ 0) : (supp w).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hw
  funext x
  by_contra hx
  have hmem : x ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  rw [h] at hmem
  exact Finset.notMem_empty x hmem

private lemma exists_minimal_conformal {n : ℕ} {z : X n → ℚ} (hz : kerR z) (hne : z ≠ 0) :
    ∃ w : X n → ℚ, kerR w ∧ w ≠ 0 ∧ conformal w z ∧
      ∀ v : X n → ℚ, kerR v → (∀ x, w x = 0 → v x = 0) → ∃ t : ℚ, v = t • w := by
  classical
  have hex : ∃ k : ℕ, ∃ w : X n → ℚ, kerR w ∧ w ≠ 0 ∧ conformal w z ∧ (supp w).card = k :=
    ⟨(supp z).card, z, hz, hne, conformal_refl z, rfl⟩
  let k0 := Nat.find hex
  rcases Nat.find_spec hex with ⟨w, hw_ker, hw_ne, hw_conf, hw_card⟩
  refine ⟨w, hw_ker, hw_ne, hw_conf, fun v hv_ker hv_supp => ?_⟩
  by_contra hnot
  push Not at hnot
  have hsne : (supp w).Nonempty := supp_nonempty_of_ne_zero hw_ne
  let M : ℚ := (supp w).sup' hsne (fun x => v x / w x)
  rcases Finset.exists_mem_eq_sup' hsne (fun x => v x / w x) with ⟨xstar, hxstar_mem, hxstar_eq⟩
  let u : X n → ℚ := M • w - v
  have hu_ker : kerR u := by
    intro i x
    have h1 := hw_ker i x
    have h2 := hv_ker i x
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination M * h1 - h2
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hnot M
    funext x
    have hx := congr_fun hu0 x
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linarith
  have hu_conf_w : conformal u w := by
    refine ⟨fun x hwx => ?_, fun x => ?_⟩
    · simp [u, hwx, hv_supp x hwx]
    · by_cases hwx : w x = 0
      · simp [hwx]
      · have hmem : x ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩
        have hle : v x / w x ≤ M := Finset.le_sup' (fun y => v y / w y) hmem
        have hcalc : u x * w x = (M - v x / w x) * (w x * w x) := by
          simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hwx]
        rw [hcalc]
        exact mul_nonneg (sub_nonneg.mpr hle) (mul_self_nonneg (w x))
  have hu_conf_z : conformal u z := conformal_trans hu_conf_w hw_conf
  have hssub : supp u ⊂ supp w := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      intro hwx
      exact hx (hu_conf_w.1 x hwx)
    · have hwxstar : w xstar ≠ 0 := (Finset.mem_filter.mp hxstar_mem).2
      have huxstar : u xstar = 0 := by
        simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have hEq : M = v xstar / w xstar := hxstar_eq
        rw [hEq, div_mul_cancel₀ _ hwxstar, sub_self]
      have hmem : xstar ∈ supp u := heq.symm ▸ hxstar_mem
      exact (Finset.mem_filter.mp hmem).2 huxstar
  have hlt : (supp u).card < Nat.find hex := by
    rw [← hw_card]
    exact Finset.card_lt_card hssub
  exact Nat.find_min hex hlt ⟨u, hu_ker, hu_ne, hu_conf_z, rfl⟩
lemma det_cons_eq_sum_cofactor {m : ℕ} (r : Fin (m + 1) → ℤ)
    (R : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (Matrix.of (Fin.cons r R)).det =
      ∑ j : Fin (m + 1), r j * ((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (Fin.cons r R)).submatrix Fin.succ j.succAbove =
      R.submatrix id j.succAbove := by
    ext a b
    rfl
  rw [hsub]
  change (-1 : ℤ) ^ j.val * r j * (R.submatrix id j.succAbove).det =
    r j * ((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det)
  ring

private lemma det_cons_cofactor_rat {m : ℕ} (r : Fin (m + 1) → ℚ)
    (R : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (Matrix.of (Fin.cons r (fun i j => (R i j : ℚ)))).det =
      ∑ j : Fin (m + 1), r j *
        (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (Matrix.of (Fin.cons r (fun i j => (R i j : ℚ)))).submatrix Fin.succ j.succAbove =
      (Int.castRingHom ℚ).mapMatrix (R.submatrix id j.succAbove) := by
    ext a b
    simp [Matrix.submatrix, Fin.cons_succ]
  rw [hsub, ← RingHom.map_det]
  change (-1 : ℚ) ^ j.val * r j * ((R.submatrix id j.succAbove).det : ℚ) =
    r j * (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ)
  push_cast
  ring

private lemma exists_conformal_circuit {n C : ℕ} (hC : MinorCap n C) {z : X n → ℚ} (hz : kerR z) (hne : z ≠ 0) :
    ∃ c : Tab n, ker c ∧ c ≠ 0 ∧ conformal (fun x => (c x : ℚ)) z ∧
      (∀ x, |c x| ≤ (C : ℤ)) ∧
      norm1 c ≤ ((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ) := by
  classical
  rcases exists_minimal_conformal hz hne with ⟨w0, hw0_ker, hw0_ne, hw0_conf, hw0_uniq⟩
  let s : ℕ := 2 ^ n
  have hs_pos : 0 < s := pow_pos (by decide) n
  let s' : ℕ := s - 1
  have hs_eq : s' + 1 = s := Nat.sub_add_cancel hs_pos
  have hcardB : Fintype.card (Bin n) = s' + 1 := by
    simp [Bin, s, hs_eq]
  let e : Fin (s' + 1) ≃ Bin n := (Fintype.equivFinOfCardEq hcardB).symm
  let BmatE : X n → Fin (s' + 1) → ℤ := fun x j => Bmat n x (e j)
  let rowQ : X n → (Fin (s' + 1) → ℚ) := fun x j => (BmatE x j : ℚ)
  let y0 : Fin (s' + 1) → ℚ := fun j => w0 (binToX (e j))
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    apply hw0_ne
    funext x
    rw [kerR_eq_Bmat hw0_ker x]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hj := congr_fun h0 j
    simp only [y0, Pi.zero_apply] at hj
    simp [hj]
  let Sset : Set (Fin (s' + 1) → ℚ) := {r | ∃ x : X n, w0 x = 0 ∧ r = rowQ x}
  let W : Submodule ℚ (Fin (s' + 1) → ℚ) := Submodule.span ℚ Sset
  -- Step 1: Show `finrank ℚ W = s'`.
  let evalW : (Fin (s' + 1) → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
    { toFun := fun y =>
        { toFun := fun v => ∑ j : Fin (s' + 1), v.1 j * y j
          map_add' := fun u v => by
            simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun a v => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              mul_assoc, Finset.mul_sum] }
      map_add' := fun y1 y2 => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun a y => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        calc ∑ j, v.1 j * (a * y j) = ∑ j, a * (v.1 j * y j) :=
              Finset.sum_congr rfl (fun j _ => by ring)
          _ = a * ∑ j, v.1 j * y j := (Finset.mul_sum _ _ _).symm }
  have hker_evalW : LinearMap.ker evalW = Submodule.span ℚ {y0} := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hy
      let v : X n → ℚ := fun x => ∑ b : Bin n, (Bmat n x b : ℚ) * y (e.symm b)
      have hv_ker : kerR v := Bmat_lift_kerR (fun b => y (e.symm b))
      have hv_zero : ∀ x, w0 x = 0 → v x = 0 := by
        intro x hwx
        have hmem : rowQ x ∈ W := Submodule.subset_span ⟨x, hwx, rfl⟩
        have h0 := LinearMap.congr_fun hy ⟨rowQ x, hmem⟩
        simp only [evalW, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
        dsimp only [v]
        rw [← Equiv.sum_comp e]
        convert h0 using 2 with j
        simp [rowQ, BmatE]
      rcases hw0_uniq v hv_ker hv_zero with ⟨t, hvt⟩
      refine ⟨t, funext fun j => ?_⟩
      have hbin := congr_fun hvt (binToX (e j))
      simp only [v, Pi.smul_apply, smul_eq_mul] at hbin
      rw [← Equiv.sum_comp e] at hbin
      have hsum : ∑ k : Fin (s' + 1), (Bmat n (binToX (e j)) (e k) : ℚ) * y (e.symm (e k)) = y j := by
        simp [Bmat_bin]
      rw [hsum] at hbin
      simpa [y0, Pi.smul_apply, smul_eq_mul] using hbin.symm
    · rintro ⟨t, rfl⟩
      ext ⟨v, hv⟩
      simp only [evalW, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro r ⟨x, hwx, rfl⟩
        have hbx := kerR_eq_Bmat hw0_ker x
        rw [hwx, ← Equiv.sum_comp e] at hbx
        calc ∑ j, rowQ x j * (t • y0) j
            = t * ∑ j, (Bmat n x (e j) : ℚ) * w0 (binToX (e j)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp [rowQ, BmatE, y0]; ring)
          _ = t * 0 := by rw [← hbx]
          _ = 0 := mul_zero t
      · simp
      · intro u1 u2 _ _ h1 h2
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
      · intro a u _ hu
        calc ∑ j, (a • u) j * (t • y0) j
            = a * ∑ j, u j * (t • y0) j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = a * 0 := by rw [hu]
          _ = 0 := mul_zero a
  have hfinrank_ker : Module.finrank ℚ (LinearMap.ker evalW) = 1 := by
    rw [hker_evalW, finrank_span_singleton hy0_ne]
  have hfinrank_ge : s' ≤ Module.finrank ℚ W := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalW
    rw [Module.finrank_fin_fun, hfinrank_ker] at hrn
    have hle : Module.finrank ℚ (LinearMap.range evalW) ≤ Module.finrank ℚ (Module.Dual ℚ W) :=
      Submodule.finrank_le _
    rw [Subspace.dual_finrank_eq] at hle
    omega
  have hfinrank_le : Module.finrank ℚ W ≤ s' := by
    let dotY0 : (Fin (s' + 1) → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v => ∑ j, v j * y0 j
        map_add' := fun u v => by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a v => by simp [mul_assoc, Finset.mul_sum] }
    have hWle : W ≤ LinearMap.ker dotY0 := by
      rw [Submodule.span_le]
      rintro r ⟨x, hwx, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotY0, LinearMap.coe_mk, AddHom.coe_mk]
      have hbx := kerR_eq_Bmat hw0_ker x
      rw [hwx, ← Equiv.sum_comp e] at hbx
      simpa [rowQ, BmatE, y0] using hbx.symm
    have hne_dot : dotY0 ≠ 0 := by
      intro h0
      apply hy0_ne
      funext j
      have hj := LinearMap.congr_fun h0 (Pi.single j 1)
      simp only [dotY0, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hj
      simpa [Pi.single_apply] using hj
    have hrange_pos : 1 ≤ Module.finrank ℚ (LinearMap.range dotY0) := by
      have hrne : LinearMap.range dotY0 ≠ ⊥ := by
        intro hbot
        apply hne_dot
        apply LinearMap.ext
        intro v
        have hv : dotY0 v ∈ LinearMap.range dotY0 := ⟨v, rfl⟩
        rw [hbot, Submodule.mem_bot] at hv
        exact hv
      exact Nat.pos_of_ne_zero (fun h0 => hrne (Submodule.finrank_eq_zero.mp h0))
    have hrn := LinearMap.finrank_range_add_finrank_ker dotY0
    rw [Module.finrank_fin_fun] at hrn
    have hle := Submodule.finrank_mono hWle
    omega
  have hfinrankW : Module.finrank ℚ W = s' := le_antisymm hfinrank_le hfinrank_ge
  -- Step 2: Pick `s'` linearly independent rows from `Sset` spanning `W`.
  rcases exists_linearIndependent ℚ Sset with ⟨I, hIsub, hIspan, hIli⟩
  have hSfin : Sset.Finite := by
    have hsub : Sset ⊆ Set.range rowQ := by
      rintro r ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    exact (Set.finite_range rowQ).subset hsub
  have hIfin : I.Finite := hSfin.subset hIsub
  have : Fintype I := hIfin.fintype
  have hIcard : Fintype.card I = s' := by
    have hIspan' : Submodule.span ℚ (Set.range (Subtype.val : I → Fin (s' + 1) → ℚ)) = W := by
      rw [Subtype.range_coe]
      exact hIspan
    have hb : Module.Basis I ℚ W :=
      (Module.Basis.span hIli).map (LinearEquiv.ofEq _ _ hIspan')
    have hcard := Module.finrank_eq_card_basis hb
    rw [hfinrankW] at hcard
    exact hcard.symm
  let eI : Fin s' ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  have hrow_ex : ∀ i : Fin s', ∃ x : X n, w0 x = 0 ∧ (eI i).1 = rowQ x := fun i =>
    hIsub (eI i).2
  choose rows hrows_zero hrows_eq using hrow_ex
  have hrows_li : LinearIndependent ℚ (fun i : Fin s' => rowQ (rows i)) := by
    have hcomp := hIli.comp eI eI.injective
    convert hcomp using 1
    funext i
    exact (hrows_eq i).symm
  have hrows_span : Submodule.span ℚ (Set.range (fun i : Fin s' => rowQ (rows i))) = W := by
    dsimp only [W]
    rw [← hIspan]
    congr 1
    ext r
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      rw [← hrows_eq i]
      exact (eI i).2
    · intro hr
      refine ⟨eI.symm ⟨r, hr⟩, ?_⟩
      rw [← hrows_eq (eI.symm ⟨r, hr⟩)]
      simp
  -- Step 3: Form the `(s') × (s'+1)` integer matrix `R` and its cofactor vector `g`.
  let R : Matrix (Fin s') (Fin (s' + 1)) ℤ := fun i j => BmatE (rows i) j
  let g : Fin (s' + 1) → ℤ := fun j => (-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det
  let c0 : Tab n := fun x => ∑ j : Fin (s' + 1), BmatE x j * g j
  have hc0_det : ∀ x : X n, c0 x = (Matrix.of (Fin.cons (BmatE x) R)).det := fun x =>
    (det_cons_eq_sum_cofactor (BmatE x) R).symm
  have hc0_ker : ker c0 := by
    have hkerR : kerR c0 := by
      have hfn : c0 = fun x => ∑ b : Bin n, (Bmat n x b : ℤ) * g (e.symm b) := by
        funext x
        dsimp only [c0, BmatE]
        rw [← Equiv.sum_comp e]
        simp
      rw [hfn]
      exact Bmat_lift_kerR (fun b => g (e.symm b))
    exact hkerR
  have hc0_bound : ∀ x : X n, |c0 x| ≤ (C : ℤ) := by
    intro x
    rw [hc0_det x]
    have hle := hC e (Fin.cons x rows)
    convert hle using 3
    ext i j
    cases i using Fin.cases <;> rfl
  -- Show `g` is orthogonal to all rows of `R`, hence to `W`, hence `c0 x = 0` whenever `w0 x = 0`.
  have hg_orth_R : ∀ i : Fin s', ∑ j : Fin (s' + 1), (R i j : ℚ) * (g j : ℚ) = 0 := by
    intro i
    have hdet : (Matrix.of (Fin.cons (R i) R)).det = 0 := by
      refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm ?_
      ext j
      rfl
    have hsum := det_cons_eq_sum_cofactor (R i) R
    rw [hdet] at hsum
    have hc := congr_arg (Int.cast (R := ℚ)) hsum.symm
    simpa [g] using hc
  have hc0_zero : ∀ x : X n, w0 x = 0 → (c0 x : ℚ) = 0 := by
    intro x hwx
    have hmem : rowQ x ∈ Submodule.span ℚ (Set.range (fun i : Fin s' => rowQ (rows i))) := by
      rw [hrows_span]
      exact Submodule.subset_span ⟨x, hwx, rfl⟩
    have hdot : ∑ j : Fin (s' + 1), rowQ x j * (g j : ℚ) = 0 := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · rintro r ⟨i, rfl⟩
        simpa [R, rowQ] using hg_orth_R i
      · simp
      · intro u1 u2 _ _ h1 h2
        simp [add_mul, Finset.sum_add_distrib, h1, h2]
      · intro a u _ hu
        calc ∑ j, (a • u) j * (g j : ℚ)
            = a * ∑ j, u j * (g j : ℚ) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
          _ = a * 0 := by rw [hu]
          _ = 0 := mul_zero a
    simpa [c0, rowQ] using hdot
  -- Show `c0 ≠ 0` by picking `v ∉ W` and taking `det (cons v R_Q) ≠ 0`.
  have hg_ne : g ≠ 0 := by
    have hWne : W ≠ ⊤ := by
      intro htop
      have h1 : Module.finrank ℚ W = s' + 1 := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hex_v : ∃ v : Fin (s' + 1) → ℚ, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hWne
      rw [eq_top_iff]
      intro v _
      exact hall v
    rcases hex_v with ⟨v, hv⟩
    let M : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℚ :=
      Matrix.of (Fin.cons v (fun i j => (R i j : ℚ)))
    have hM_li : LinearIndependent ℚ (fun i => M i) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hf0 : f 0 = 0 := by
        by_contra hne0
        apply hv
        rw [← hrows_span]
        have hv_eq : v = ∑ i : Fin s', (-(f i.succ / f 0)) • rowQ (rows i) := by
          funext j
          have hfj := congr_fun hf j
          rw [Fin.sum_univ_succ] at hfj
          simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.zero_apply] at hfj ⊢
          have : f 0 * v j = -(∑ i : Fin s', f i.succ * (R i j : ℚ)) := by linarith
          calc v j = (f 0 * v j) / f 0 := by field_simp [hne0]
            _ = (-(∑ i : Fin s', f i.succ * (R i j : ℚ))) / f 0 := by rw [this]
            _ = ∑ i : Fin s', -(f i.succ / f 0) * rowQ (rows i) j := by
                rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
                apply Finset.sum_congr rfl
                intro i _
                simp only [rowQ, R]
                ring
        rw [hv_eq]
        exact Submodule.sum_mem _ (fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
      intro a
      refine Fin.cases hf0 (fun i => ?_) a
      have hf_tail : ∑ k : Fin s', f k.succ • rowQ (rows k) = 0 := by
        rw [Fin.sum_univ_succ] at hf
        rw [hf0, zero_smul, zero_add] at hf
        exact hf
      exact (Fintype.linearIndependent_iff.mp hrows_li) (fun k => f k.succ) hf_tail i
    have hdet_ne : M.det ≠ 0 := by
      intro hdet0
      have hnotu : ¬ IsUnit M := by
        rw [Matrix.isUnit_iff_isUnit_det]
        simp [hdet0]
      have hrank := Matrix.linearIndependent_rows_iff_isUnit (A := M)
      exact hnotu (hrank.mp hM_li)
    have hsum_ne : ∑ j : Fin (s' + 1), v j * (g j : ℚ) ≠ 0 := by
      have h := det_cons_cofactor_rat v R
      change ∑ j : Fin (s' + 1), v j * (((-1 : ℤ) ^ j.val * (R.submatrix id j.succAbove).det : ℤ) : ℚ) ≠ 0
      rw [← h]
      exact hdet_ne
    intro hg0
    apply hsum_ne
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hj := congr_fun hg0 j
    simp [hj]
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    apply hg_ne
    funext j
    have hj := congr_fun h0 (binToX (e j))
    simp only [c0, BmatE, Bmat_bin, Pi.zero_apply] at hj
    simpa using hj
  -- Step 4: Scale `c0` by sign to conform to `w0` (hence to `z`).
  rcases hw0_uniq (fun x => (c0 x : ℚ)) (kerR_cast_rat hc0_ker) hc0_zero with ⟨t, ht⟩
  have ht_ne : t ≠ 0 := by
    intro ht0
    apply hc0_ne
    funext x
    have hx := congr_fun ht x
    simp only [ht0, zero_smul, Pi.zero_apply] at hx
    exact_mod_cast hx
  let c : Tab n := if 0 < t then c0 else -c0
  have hc_ker : ker c := by
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_ker
    · simp only [c, hpos, ↓reduceIte]
      intro i x
      have h := hc0_ker i x
      unfold line at h ⊢
      simp only [Pi.neg_apply]
      omega
  have hc_ne : c ≠ 0 := by
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_ne
    · simp only [c, hpos, ↓reduceIte, neg_ne_zero]
      exact hc0_ne
  have hc_conf_w0 : conformal (fun x => (c x : ℚ)) w0 := by
    have hcast : (fun x => (c x : ℚ)) = (|t| • w0) := by
      funext x
      by_cases hpos : 0 < t
      · simp only [c, hpos, ↓reduceIte, abs_of_pos hpos]
        exact congr_fun ht x
      · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht_ne
        simp only [c, hpos, ↓reduceIte, Pi.neg_apply, Int.cast_neg, abs_of_neg hneg,
          Pi.smul_apply, smul_eq_mul, neg_mul]
        have hx := congr_fun ht x
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        linarith
    rw [hcast]
    refine ⟨fun x hwx => by simp [hwx], fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have : |t| * w0 x * w0 x = |t| * (w0 x * w0 x) := by ring
    rw [this]
    exact mul_nonneg (abs_nonneg t) (mul_self_nonneg (w0 x))
  have hc_bound : ∀ x, |c x| ≤ (C : ℤ) := by
    intro x
    by_cases hpos : 0 < t
    · simpa [c, hpos] using hc0_bound x
    · simpa [c, hpos, abs_neg] using hc0_bound x
  have hc_norm : norm1 c ≤ ((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ) := by
    unfold norm1
    let U := Finset.univ.image rows
    have hu : U.card = s' := by
      have inj : Function.Injective rows :=
        fun i j h => hrows_li.injective (congrArg rowQ h)
      simp [U,Finset.card_image_of_injective _ inj]
    have mask (x) : |c x| ≤ if x ∉ U then (C : ℤ) else 0 := by
      split
      · exact hc_bound x
      · rename_i h
        push Not at h
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        have h0 : c (rows i) = 0 := by
          simpa using hc_conf_w0.1 _ (hrows_zero i)
        simp [h0]
    apply (Finset.sum_le_sum (fun x _ => mask x)).trans
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have card : (Finset.univ.filter (fun x => x ∉ U)).card = 3^n - (2^n - 1) := by
      rw [show Finset.univ.filter (fun x => x ∉ U) = Finset.univ \ U by ext; simp,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hu]
      simp [X,T,s',s]
    rw [card]
  exact ⟨c, hc_ker, hc_ne, conformal_trans hc_conf_w0 hw0_conf, hc_bound, hc_norm⟩

/-! ## Section 4: Conformal decomposition and finite-bound fiber connectivity -/

/-- Parameters giving tables supported inside the support of z. -/
private def supported {n : ℕ} (z : X n → ℚ) : Submodule ℚ (Bin n → ℚ) where
  carrier := {y | ∀ x, z x = 0 → ∑ b, (Bmat n x b : ℚ) * y b = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro r a ha x hx
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum, ha x hx, mul_zero]

private lemma binary_mem {n : ℕ} {z : X n → ℚ} (hz : kerR z) :
    (fun b => z (binToX b)) ∈ supported z :=
  fun x hx => (kerR_eq_Bmat hz x).symm.trans hx

private lemma conformal_decomp {n C : ℕ} (hC : MinorCap n C) :
    ∀ k (z : X n → ℚ), kerR z → Module.finrank ℚ (supported z) ≤ k →
      ∃ L : List (ℚ × Tab n),
        L.length ≤ k ∧
        (∀ p ∈ L, 0 < p.1 ∧ ker p.2 ∧ p.2 ≠ 0 ∧
          conformal (fun x => (p.2 x : ℚ)) z ∧
          norm1 p.2 ≤ ((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ)) ∧
        ∀ x, z x = (L.map (fun p => p.1 * (p.2 x : ℚ))).sum := by
  classical
  intro k
  induction k with
  | zero =>
    intro z hz hk
    have hz0 : z = 0 := by
      have bot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      have h := binary_mem hz
      rw [bot,Submodule.mem_bot] at h
      funext x
      rw [kerR_eq_Bmat hz x]
      simp [show ∀ b, z (binToX b) = 0 from fun b => congrFun h b]
    refine ⟨[], le_rfl, by simp, fun x => by simp [hz0]⟩
  | succ k ih =>
    intro z hz hk
    by_cases hz0 : z = 0
    · refine ⟨[], Nat.zero_le _, by simp, fun x => by simp [hz0]⟩
    · rcases exists_conformal_circuit hC hz hz0 with ⟨c, hc_ker, hc_ne, hc_conf, _, hc_norm⟩
      let cQ : X n → ℚ := fun x => (c x : ℚ)
      have hcQ_ne : cQ ≠ 0 := by
        intro h0
        apply hc_ne
        funext x
        have hx : (c x : ℚ) = 0 := congr_fun h0 x
        exact_mod_cast hx
      have hsne : (supp cQ).Nonempty := supp_nonempty_of_ne_zero hcQ_ne
      let α : ℚ := (supp cQ).inf' hsne (fun x => z x / cQ x)
      rcases Finset.exists_mem_eq_inf' hsne (fun x => z x / cQ x) with ⟨xstar, hxstar_mem, hxstar_eq⟩
      have hratio_pos : ∀ x ∈ supp cQ, 0 < z x / cQ x := by
        intro x hx
        have hcx : cQ x ≠ 0 := (Finset.mem_filter.mp hx).2
        have hzx : z x ≠ 0 := fun h0 => hcx (hc_conf.1 x h0)
        have hmul : 0 < cQ x * z x := lt_of_le_of_ne (hc_conf.2 x) (Ne.symm (mul_ne_zero hcx hzx))
        have hdiv : z x / cQ x = (cQ x * z x) / (cQ x * cQ x) := by field_simp [hcx]
        rw [hdiv]
        exact div_pos hmul (mul_self_pos.mpr hcx)
      have hα_pos : 0 < α := by
        dsimp only [α]
        rw [hxstar_eq]
        exact hratio_pos xstar hxstar_mem
      let z' : X n → ℚ := z - α • cQ
      have hz'_ker : kerR z' := by
        intro i x
        have h1 := hz i x
        have h2 := kerR_cast_rat hc_ker i x
        simp only [z', cQ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination h1 - α * h2
      have hz'_conf : conformal z' z := by
        refine ⟨fun x hzx => ?_, fun x => ?_⟩
        · have hc0 : cQ x = 0 := hc_conf.1 x hzx
          simp [z', hzx, hc0]
        · by_cases hcx : cQ x = 0
          · simp [z', hcx, mul_self_nonneg]
          · have hmem : x ∈ supp cQ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
            have hle : α ≤ z x / cQ x := Finset.inf'_le (fun y => z y / cQ y) hmem
            have hzx : z x ≠ 0 := fun h0 => hcx (hc_conf.1 x h0)
            have hmul_pos : 0 < cQ x * z x :=
              lt_of_le_of_ne (hc_conf.2 x) (Ne.symm (mul_ne_zero hcx hzx))
            have hcalc : z' x * z x = (z x / cQ x - α) * (cQ x * z x) := by
              simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [hcx]
            rw [hcalc]
            exact mul_nonneg (sub_nonneg.mpr hle) (le_of_lt hmul_pos)
      have strict : supported z' < supported z := by
        refine ⟨fun _ h x hx => h x (hz'_conf.1 x hx),fun h => ?_⟩
        have hcxstar : cQ xstar ≠ 0 := (Finset.mem_filter.mp hxstar_mem).2
        have hzxstar : z xstar ≠ 0 := fun h0 => hcxstar (hc_conf.1 xstar h0)
        have hz'xstar : z' xstar = 0 := by
          simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hEq : α = z xstar / cQ xstar := hxstar_eq
          rw [hEq, div_mul_cancel₀ _ hcxstar, sub_self]
        exact hzxstar ((kerR_eq_Bmat hz xstar).trans (h (binary_mem hz) xstar hz'xstar))
      have hcard' : Module.finrank ℚ (supported z') ≤ k := by
        have hlt := Submodule.finrank_lt_finrank_of_lt strict
        omega
      rcases ih z' hz'_ker hcard' with ⟨L, hLlen, hLprop, hLsum⟩
      refine ⟨(α, c) :: L, by simp; omega, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hmemL
        · exact ⟨hα_pos, hc_ker, hc_ne, hc_conf, hc_norm⟩
        · rcases hLprop p hmemL with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, h2, h3, conformal_trans h4 hz'_conf, h5⟩
      · intro x
        simp only [List.map_cons, List.sum_cons, ← hLsum x, z', cQ, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring

private lemma list_neg_sum {α : Type*} (L : List α) (f : α → ℚ) :
    -(L.map f).sum = (L.map (fun a => -(f a))).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, neg_add, ih]

private lemma list_abs_sum_le {α : Type*} (L : List α) (f : α → ℚ) :
    |(L.map f).sum| ≤ (L.map (fun a => |f a|)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

private lemma list_sum_map_le {α : Type*} (L : List α) (f g : α → ℚ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

private lemma list_sum_map_le_const {α : Type*} (L : List α) (f : α → ℚ) (C : ℚ)
    (h : ∀ a ∈ L, f a ≤ C) : (L.map f).sum ≤ (L.length : ℚ) * C := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    linarith

private lemma finset_sum_list_map_comm {ι α : Type*} (s : Finset ι) (L : List α) (f : α → ι → ℚ) :
    ∑ i ∈ s, (L.map (fun a => f a i)).sum = (L.map (fun a => ∑ i ∈ s, f a i)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- Helper: in a conformal positive sum, each summand is bounded cellwise by the total. -/
private lemma conformal_term_abs_le {n : ℕ} {z : X n → ℚ} {L : List (ℚ × Tab n)}
    (hL : ∀ p ∈ L, 0 < p.1 ∧ conformal (fun x => (p.2 x : ℚ)) z)
    (hsum : ∀ x, z x = (L.map (fun p => p.1 * (p.2 x : ℚ))).sum)
    {p0 : ℚ × Tab n} (hp0 : p0 ∈ L) (hge1 : 1 ≤ p0.1) (x : X n) :
    |(p0.2 x : ℚ)| ≤ |z x| := by
  have hterm_sign : ∀ p ∈ L, 0 ≤ p.1 * (p.2 x : ℚ) * z x := by
    intro p hp
    rcases hL p hp with ⟨hα, hconf⟩
    have : p.1 * (p.2 x : ℚ) * z x = p.1 * ((p.2 x : ℚ) * z x) := by ring
    rw [this]
    exact mul_nonneg (le_of_lt hα) (hconf.2 x)
  have hsum_abs : |z x| = (L.map (fun p => |p.1 * (p.2 x : ℚ)|)).sum := by
    by_cases hzx : z x = 0
    · rw [hzx, abs_zero]
      symm
      refine List.sum_eq_zero ?_
      intro y hy
      rcases List.mem_map.mp hy with ⟨p, hp, rfl⟩
      have h0 := (hL p hp).2.1 x hzx
      simp [h0]
    · by_cases hpos : 0 < z x
      · rw [abs_of_pos hpos, hsum x]
        congr 1
        refine List.map_congr_left (fun p hp => ?_)
        have hnn : 0 ≤ p.1 * (p.2 x : ℚ) :=
          nonneg_of_mul_nonneg_left (hterm_sign p hp) hpos
        exact (abs_of_nonneg hnn).symm
      · have hneg : z x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hzx
        rw [abs_of_neg hneg, hsum x, list_neg_sum]
        congr 1
        refine List.map_congr_left (fun p hp => ?_)
        have hnp : p.1 * (p.2 x : ℚ) ≤ 0 :=
          nonpos_of_mul_nonneg_left (hterm_sign p hp) hneg
        exact (abs_of_nonpos hnp).symm
  have hle_sum : |p0.1 * (p0.2 x : ℚ)| ≤ (L.map (fun p => |p.1 * (p.2 x : ℚ)|)).sum :=
    List.single_le_sum (fun y hy => by
      rcases List.mem_map.mp hy with ⟨p, _, rfl⟩
      exact abs_nonneg _) _ (List.mem_map.mpr ⟨p0, hp0, rfl⟩)
  rw [hsum_abs]
  calc |(p0.2 x : ℚ)| = 1 * |(p0.2 x : ℚ)| := (one_mul _).symm
    _ ≤ p0.1 * |(p0.2 x : ℚ)| := mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
    _ = |p0.1 * (p0.2 x : ℚ)| := by rw [abs_mul, abs_of_pos (hL p0 hp0).1]
    _ ≤ _ := hle_sum

/-- Helper: integer step along a conforming bounded vector strictly reduces `norm1`. -/
private lemma step_norm1_lt {n : ℕ} {p q c : Tab n}
    (hc_ne : c ≠ 0)
    (hconf : conformal (fun x => (c x : ℚ)) (fun x => (q x - p x : ℚ)))
    (hle : ∀ x, |c x| ≤ |q x - p x|) :
    norm1 (q - (p + c)) < norm1 (q - p) := by
  have hcell : ∀ x, |q x - (p x + c x)| = |q x - p x| - |c x| := by
    intro x
    by_cases hcz : c x = 0
    · simp [hcz]
    · have hq : 0 ≤ (c x : ℚ) * (q x - p x : ℚ) := hconf.2 x
      have hmul : 0 ≤ c x * (q x - p x) := by exact_mod_cast hq
      have hax := hle x
      by_cases hc0 : 0 ≤ c x
      · have hcp : 0 < c x := lt_of_le_of_ne hc0 (Ne.symm hcz)
        have hd0 : 0 ≤ q x - p x := nonneg_of_mul_nonneg_right hmul hcp
        rw [abs_of_nonneg hc0, abs_of_nonneg hd0] at hax ⊢
        rw [abs_of_nonneg (by omega)]
        omega
      · have hcn : c x < 0 := not_le.mp hc0
        have hdn : q x - p x ≤ 0 := nonpos_of_mul_nonneg_right hmul hcn
        rw [abs_of_neg hcn, abs_of_nonpos hdn] at hax ⊢
        rw [abs_of_nonpos (by omega)]
        omega
  have hpos_c : 0 < norm1 c := by
    unfold norm1
    have hex : ∃ x, c x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    rcases hex with ⟨x0, hx0⟩
    exact Finset.sum_pos' (fun x _ => abs_nonneg _) ⟨x0, Finset.mem_univ x0, abs_pos.mpr hx0⟩
  have hdiff : norm1 (q - (p + c)) = norm1 (q - p) - norm1 c := by
    unfold norm1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x _ => by simp only [Pi.sub_apply, Pi.add_apply]; exact hcell x)
  omega

/-- **Theorem 1 (Upper Connectivity Bound):** For every `n : ℕ`, the set of zero-line integer moves
    with L1 norm at most `2^n * (3^n - (2^n - 1)) * C` connects every nonnegative integer fiber. -/
theorem connects_of_minorCap {n C : ℕ} (hC : MinorCap n C) :
    connects {m : Tab n | ker m ∧ norm1 m ≤ (2 ^ n : ℤ) * (((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ))} := by
  classical
  let M : Set (Tab n) := {m : Tab n | ker m ∧ norm1 m ≤ (2 ^ n : ℤ) * (((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ))}
  suffices h : ∀ d : ℕ, ∀ p q : Tab n, fiber p p → fiber p q →
      (norm1 (q - p)).toNat ≤ d →
      Relation.ReflTransGen (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p q by
    intro p q hpp hpq
    exact h (norm1 (q - p)).toNat p q hpp hpq le_rfl
  intro d
  induction d with
  | zero =>
    intro p q _ _ hd
    have hnn : 0 ≤ norm1 (q - p) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h0 : norm1 (q - p) = 0 := by omega
    have heq : p = q := by
      funext x
      have hx : |q x - p x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (fun y _ => abs_nonneg (q y - p y))).mp h0 x (Finset.mem_univ x)
      exact (sub_eq_zero.mp (abs_eq_zero.mp hx)).symm
    subst heq
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro p q hpp hpq hd
    by_cases heq : p = q
    · subst heq
      exact Relation.ReflTransGen.refl
    · let zInt : Tab n := q - p
      have hz_ker : ker zInt := by
        intro i x
        have h1 := hpq.2 i x
        unfold line at h1 ⊢
        dsimp only [zInt, Pi.sub_apply]
        omega
      let zQ : X n → ℚ := fun x => (zInt x : ℚ)
      have hzQ_ker : kerR zQ := kerR_cast_rat hz_ker
      have hcard : Module.finrank ℚ (supported zQ) ≤ 2 ^ n := by
        apply (supported zQ).finrank_le.trans
        simp [Bin]
      rcases conformal_decomp hC (2 ^ n) zQ hzQ_ker hcard with ⟨L, hLlen, hLprop, hLsum⟩
      by_cases hex : ∃ p0 ∈ L, (1 : ℚ) ≤ p0.1
      · rcases hex with ⟨⟨α0, c0⟩, hp0, hge1⟩
        rcases hLprop (α0, c0) hp0 with ⟨_, hc0_ker, hc0_ne, hc0_conf, hc0_norm⟩
        have hc0_conf' : conformal (fun x => (c0 x : ℚ)) (fun x => (q x : ℚ) - (p x : ℚ)) := by
          simpa [zQ, zInt, Pi.sub_apply] using hc0_conf
        have hle_cell : ∀ x, |c0 x| ≤ |q x - p x| := by
          intro x
          have hq := conformal_term_abs_le
            (fun r hr => ⟨(hLprop r hr).1, (hLprop r hr).2.2.2.1⟩) hLsum hp0 hge1 x
          have hq' : |(c0 x : ℚ)| ≤ |(q x - p x : ℚ)| := by simpa [zQ, zInt] using hq
          exact_mod_cast hq'
        let p' : Tab n := p + c0
        have hp'_fiber : fiber p p' := by
          refine ⟨fun x => ?_, fun i x => ?_⟩
          · have hp0x := hpp.1 x
            have hq0x := hpq.1 x
            have hax := hle_cell x
            have hmul : 0 ≤ c0 x * (q x - p x) := by
              have hq : (0 : ℚ) ≤ ((c0 x * (q x - p x) : ℤ) : ℚ) := by
                push_cast
                exact hc0_conf'.2 x
              exact_mod_cast hq
            simp only [p', Pi.add_apply]
            by_cases hc : 0 ≤ c0 x
            · omega
            · have hcn : c0 x < 0 := not_le.mp hc
              have hdn : q x - p x ≤ 0 := nonpos_of_mul_nonneg_right hmul hcn
              rw [abs_of_neg hcn, abs_of_nonpos hdn] at hax
              omega
          · have hck : line c0 i x = 0 := hc0_ker i x
            unfold line at hck ⊢
            dsimp only [p', Pi.add_apply]
            omega
        have hc0_in_M : p' - p ∈ M := by
          have hsub : p' - p = c0 := by funext x; simp [p']
          rw [hsub]
          refine ⟨hc0_ker, ?_⟩
          exact hc0_norm.trans (le_mul_of_one_le_left (by positivity)
            (one_le_pow₀ (by decide)))
        have hstep : Relation.ReflTransGen
            (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p p' :=
          Relation.ReflTransGen.single ⟨hpp, hp'_fiber, Or.inl hc0_in_M⟩
        have hlt : norm1 (q - p') < norm1 (q - p) := step_norm1_lt hc0_ne hc0_conf' hle_cell
        have hnn : 0 ≤ norm1 (q - p) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hnn' : 0 ≤ norm1 (q - p') := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        have hd' : (norm1 (q - p')).toNat ≤ d := by omega
        have hp'p' : fiber p' p' := ⟨hp'_fiber.1, fun _ _ => rfl⟩
        have hp'q : fiber p' q := ⟨hpq.1, fun i x => (hpq.2 i x).trans (hp'_fiber.2 i x).symm⟩
        have htail := ih p' q hp'p' hp'q hd'
        have htail' : Relation.ReflTransGen
            (fun x y => fiber p x ∧ fiber p y ∧ (y - x ∈ M ∨ x - y ∈ M)) p' q :=
          Relation.ReflTransGen.mono (fun x y hxy =>
            ⟨⟨hxy.1.1, fun i u => (hxy.1.2 i u).trans (hp'_fiber.2 i u)⟩,
             ⟨hxy.2.1.1, fun i u => (hxy.2.1.2 i u).trans (hp'_fiber.2 i u)⟩,
             hxy.2.2⟩) _ _ htail
        exact hstep.trans htail'
      · push Not at hex
        -- Every multiplier satisfies `α < 1`, so `zInt = q - p` itself has `norm1 ≤ 2^n * (3^n - (2^n - 1)) * C`.
        have hz_norm_rat : (norm1 zInt : ℚ) ≤ (2 ^ n : ℚ) * (((3^n - (2^n - 1) : ℕ) : ℚ) * (C : ℚ)) := by
          have hcell : ∀ x : X n, |(zInt x : ℚ)| ≤ (L.map (fun r => |(r.2 x : ℚ)|)).sum := by
            intro x
            calc |(zInt x : ℚ)| = |(L.map (fun r => r.1 * (r.2 x : ℚ))).sum| := by
                  rw [← hLsum x]
              _ ≤ (L.map (fun r => |r.1 * (r.2 x : ℚ)|)).sum := list_abs_sum_le L _
              _ ≤ (L.map (fun r => |(r.2 x : ℚ)|)).sum :=
                  list_sum_map_le L _ _ (fun r hr => by
                    rw [abs_mul, abs_of_pos (hLprop r hr).1]
                    exact mul_le_of_le_one_left (abs_nonneg _) (le_of_lt (hex r hr)))
          have hswap : (∑ x : X n, (L.map (fun r => |(r.2 x : ℚ)|)).sum) =
              (L.map (fun r => (norm1 r.2 : ℚ))).sum := by
            rw [finset_sum_list_map_comm]
            congr 1
            refine List.map_congr_left (fun r _ => ?_)
            unfold norm1
            simp
          have hbound_list : (L.map (fun r => (norm1 r.2 : ℚ))).sum ≤
              (L.length : ℚ) * (((3^n - (2^n - 1) : ℕ) : ℚ) * (C : ℚ)) :=
            list_sum_map_le_const L _ _ (fun r hr => by exact_mod_cast (hLprop r hr).2.2.2.2)
          have hnorm_eq : (norm1 zInt : ℚ) = ∑ x : X n, |(zInt x : ℚ)| := by
            unfold norm1
            simp
          rw [hnorm_eq]
          have hlenQ : (L.length : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast hLlen
          have hstep1 : ∑ x : X n, |(zInt x : ℚ)| ≤
              (2 : ℚ) ^ n * (((3^n - (2^n - 1) : ℕ) : ℚ) * (C : ℚ)) :=
            (Finset.sum_le_sum (fun x _ => hcell x)).trans
              ((le_of_eq hswap).trans
                (hbound_list.trans (mul_le_mul_of_nonneg_right hlenQ (by positivity))))
          exact hstep1
        have hz_norm : norm1 zInt ≤ (2 ^ n : ℤ) * (((3^n - (2^n - 1) : ℕ) : ℤ) * (C : ℤ)) := by
          exact_mod_cast hz_norm_rat
        exact Relation.ReflTransGen.single ⟨hpp, hpq, Or.inl ⟨hz_ker, hz_norm⟩⟩

#print axioms MinorCap
#print axioms binFactor_line_sum
#print axioms binFactor_bin
#print axioms Bmat_line_zero
#print axioms Bmat_bin
#print axioms kerR_cast_rat
#print axioms kerR_eq_Bmat
#print axioms Bmat_lift_kerR
#print axioms conformal_refl
#print axioms conformal_trans
#print axioms supp_nonempty_of_ne_zero
#print axioms exists_minimal_conformal
#print axioms det_cons_eq_sum_cofactor
#print axioms det_cons_cofactor_rat
#print axioms exists_conformal_circuit
#print axioms supported
#print axioms binary_mem
#print axioms conformal_decomp
#print axioms list_neg_sum
#print axioms list_abs_sum_le
#print axioms list_sum_map_le
#print axioms list_sum_map_le_const
#print axioms finset_sum_list_map_comm
#print axioms conformal_term_abs_le
#print axioms step_norm1_lt
#print axioms connects_of_minorCap
end CircuitTransfer
