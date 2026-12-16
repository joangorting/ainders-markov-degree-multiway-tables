import CircuitTransfer
import Coprime

/-! Extract an anchored primitive circuit and transfer any rational ratio
forced by zeros to the degree in Paper 11. -/
noncomputable section
namespace Gamma
open Fiber75 CircuitTransfer Finset
variable {n : ℕ}

private lemma extract (a : Tab n) (u : X n) (ha : ker a) (hu : a u ≠ 0) :
    ∃ c : Tab n, primitiveCircuit c ∧ c u ≠ 0 ∧ ∀ x, a x = 0 → c x = 0 := by
  classical
  let P (c : Tab n) := ker c ∧ 0 < c u ∧ ∀ x, a x = 0 → c x = 0
  let S (c : Tab n) := univ.filter fun x => c x ≠ 0
  have hex : ∃ k, ∃ c, P c ∧ (S c).card = k := by
    rcases lt_or_gt_of_ne hu with h|h
    · refine ⟨_, -a, ⟨?_, by simpa using h, fun x e => by simp [e]⟩, rfl⟩
      intro i x
      have hh := ha i x
      simp only [line, Pi.neg_apply] at hh ⊢
      omega
    · exact ⟨_,a,⟨ha,h,fun _ e => e⟩,rfl⟩
  have he : ∃ m : ℕ, ∃ c, P c ∧ (S c).card = Nat.find hex ∧ c u = (m:ℤ) := by
    obtain ⟨c,hc,e⟩ := Nat.find_spec hex
    exact ⟨(c u).toNat,c,hc,e,(Int.toNat_of_nonneg hc.2.1.le).symm⟩
  obtain ⟨c,⟨hc,cp,h0⟩,hS,cm⟩ := Nat.find_spec he
  refine ⟨c,⟨hc,fun e => cp.ne' (congrFun e u),?_⟩,cp.ne',h0⟩
  intro z hz hsub
  have minimal (w : Tab n) (hw : ker w) (hp : 0 < w u) (hs : ∀ x, c x = 0 → w x = 0) :
      c u ≤ w u ∧ ∀ x, w x = 0 → c x = 0 := by
    have pw : P w := ⟨hw,hp,fun x h => hs x (h0 x h)⟩
    have sw : S w ⊆ S c := by
      intro x hx
      simp only [S,mem_filter,mem_univ,true_and] at hx ⊢
      exact mt (hs x) hx
    have eq := eq_of_subset_of_card_le sw (hS.le.trans (Nat.find_min' hex ⟨w,pw,rfl⟩))
    have L := Nat.find_min' he (m := (w u).toNat) ⟨w,pw,by rw [eq,hS],(Int.toNat_of_nonneg hp.le).symm⟩
    refine ⟨by omega, fun x h => ?_⟩
    by_contra e
    have mem : x ∈ S c := by simp [S,e]
    rw [← eq] at mem
    simp [S,h] at mem
  let t := z u / c u
  let d : Tab n := fun x => z x - t * c x
  have hd : ker d := by
    intro i x
    have H := hz i x
    have G := hc i x
    unfold line at H G ⊢
    unfold d
    linear_combination H - t * G
  have ds (x) (h : c x = 0) : d x = 0 := by simp [d,h,hsub x h]
  have du : d u = 0 := by
    have e : d u = z u % c u := by
      unfold d t
      rw [mul_comm]
      have := Int.emod_add_mul_ediv (z u) (c u)
      omega
    have := Int.emod_nonneg (z u) cp.ne'
    have lt := Int.emod_lt_of_pos (z u) cp
    by_contra hn
    have := (minimal _ hd (by omega) ds).1
    omega
  refine ⟨t, fun x => sub_eq_zero.mp (show d x = 0 from ?_)⟩
  by_contra ne
  let w : Tab n := fun i => d x * d x * c i - c x * d x * d i
  have kw : ker w := by
    intro i y
    have H := hd i y
    have G := hc i y
    unfold line at H G ⊢
    unfold w
    linear_combination d x * d x * G - c x * d x * H
  have wp : 0 < w u := by
    simp only [w,du,mul_zero,sub_zero]
    exact mul_pos (mul_self_pos.mpr ne) cp
  exact ne (ds x ((minimal _ kw wp (fun i hi => by simp [w,hi,ds i hi])).2 x (by unfold w; ring)))

abbrev Bit := Fin 2
abbrev Cube (ι : Type) := ι → Bit
abbrev V (ι : Type) := Cube ι → ℚ
def coeff {ι : Type} [Fintype ι] (r : ι → T) (b : Cube ι) : ℚ :=
  ∏ i, (binFactor (r i) (b i) : ℚ)
def ev {ι : Type} [Fintype ι] (r : ι → T) (v : V ι) : ℚ := by
  classical exact ∑ b, coeff r b * v b
def pt {ι : Type} (b : Cube ι) : ι → T := fun i => (b i).castSucc
lemma coeff_pt {ι : Type} [Fintype ι] [DecidableEq ι] (a b : Cube ι) :
    coeff (pt a) b = if a = b then 1 else 0 := by
  have h (x y : Bit) : (binFactor x.castSucc y : ℚ) = if x = y then 1 else 0 := by
    fin_cases x <;> fin_cases y <;> decide
  simp only [coeff,pt,h,prod_boole,mem_univ,true_implies]
  simp only [← funext_iff]
@[simp] lemma ev_pt {ι : Type} [Fintype ι] (a : Cube ι) (v : V ι) : ev (pt a) v = v a := by
  classical
  simp [ev,coeff_pt]
def Pres {ι : Type} [Fintype ι] (v w : V ι) : Prop :=
  ∀ r, ev r v = 0 → ev r w = 0

theorem ratio {ι : Type} [Fintype ι] (hn : 0 < Fintype.card ι)
    (D : ℕ → ℕ) (hD : Spec79.Reference D) (v : V ι) (a b : Cube ι) (m : ℕ)
    (ha : v a ≠ 0) (h : ∀ w, Pres v w → w b = (m:ℚ) * w a) :
    m ≤ D (Fintype.card ι + 1) := by
  classical
  let k := Fintype.card ι
  let e : ι ≃ Fin k := Fintype.equivFin ι
  let E : Cube ι ≃ Bin k := e.arrowCongr (Equiv.refl _)
  let R : (ι → T) ≃ X k := e.arrowCongr (Equiv.refl _)
  have he (r : ι → T) (w : V ι) :
      ev r w = ∑ j : Bin k, (Bmat k (R r) j : ℚ) * w (E.symm j) := by
    apply Fintype.sum_equiv E
    intro x
    rw [Equiv.symm_apply_apply]
    congr 1
    unfold coeff Bmat
    rw [Int.cast_prod]
    apply Fintype.prod_equiv e
    intro i
    simp [R,E]
  let q : X k → ℚ := fun x => ∑ j : Bin k, (Bmat k x j : ℚ) * v (E.symm j)
  have hq : kerR q := Bmat_lift_kerR _
  have qr (r) : q (R r) = ev r v := (he r v).symm
  let L := ∏ x, (q x).den
  have lp : 0 < L := prod_pos fun _ _ => Rat.den_pos _
  have intq (x) : ∃ z : ℤ, (z:ℚ) = (L:ℚ) * q x := by
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun i => (q i).den) (mem_univ x)
    refine ⟨(d:ℤ) * (q x).num, ?_⟩
    unfold L
    rw [hd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (d:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose z hz using intq
  have kz : ker z := by
    intro i x
    apply Int.cast_injective (α := ℚ)
    simp only [line, Int.cast_add, hz, ← mul_add, hq i x, mul_zero, Int.cast_zero]
  have za : z (R (pt a)) ≠ 0 := by
    intro eq
    have H := hz (R (pt a))
    rw [eq,Int.cast_zero,qr,ev_pt] at H
    exact (mul_ne_zero (by positivity : (L:ℚ) ≠ 0) ha) H.symm
  obtain ⟨c,hc,ca,hsub⟩ := extract z _ kz za
  let w : V ι := fun i => c (R (pt i))
  have kc : kerR (fun x => (c x : ℚ)) := by
    intro i x
    have H := hc.1 i x
    unfold line at H
    simpa using congrArg (Int.cast (R := ℚ)) H
  have er (r) : ev r w = (c (R r) : ℚ) := by
    rw [he,kerR_eq_Bmat kc]
    have hh (j : Bin k) : R (pt (E.symm j)) = binToX j := by
      funext i
      simp [R,E,pt,binToX]
      rfl
    simp only [w,hh]
  have pw : Pres v w := by
    intro r hr
    rw [er, Int.cast_eq_zero]
    apply hsub
    apply Int.cast_injective (α := ℚ)
    rw [hz,qr,hr,mul_zero,Int.cast_zero]
  have eq : c (R (pt b)) = (m:ℤ) * c (R (pt a)) := by
    have H := h w pw
    unfold w at H
    exact_mod_cast H
  have bound := SmithMarkov.forced_degree D hD _ hn hc
  have le : |c (R (pt b))| ≤ norm1 c := single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [eq,abs_mul,abs_of_nonneg (Int.natCast_nonneg m)] at le
  have one : 1 ≤ |c (R (pt a))| := by have := abs_pos.mpr ca; omega
  exact_mod_cast (le_trans (le_mul_of_one_le_right (Int.natCast_nonneg m) one) (le.trans bound))
end Gamma

namespace Gamma
open Fiber75
variable {ι σ τ : Type} [Fintype ι]
def Tracks (v w : σ → V ι) : Prop :=
  ∀ i j r d, (d = (1:ℚ) ∨ d = -1) → ev r (v i) = d * ev r (v j) →
    ev r (w i) = d * ev r (w j)
variable {v w : σ → V ι}
lemma Tracks.pre (h : Tracks v w) (f : τ → σ) : Tracks (v ∘ f) (w ∘ f) :=
  fun i j => h (f i) (f j)
lemma Tracks.eq (h : Tracks v w) (i j : σ) (a : Cube ι) (e : v i a = v j a) :
    w i a = w j a := by
  simpa using h i j (pt a) 1 (Or.inl rfl) (by simpa using e)
lemma Tracks.zero (h : Tracks v w) (i : σ) (r : ι → T) (e : ev r (v i) = 0) :
    ev r (w i) = 0 := by
  have H := h i i r (-1) (Or.inr rfl) (by rw [e,mul_zero])
  linarith
end Gamma
