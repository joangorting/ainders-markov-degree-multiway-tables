import GammaCore

/-! Address a fixed number of registers by unit vectors. Subcube zeros
compare registers at the same measurement, with either sign. -/
noncomputable section
namespace Gamma
open Fiber75 Finset
variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

def hot (i : σ) : Cube σ := fun j => if i = j then 1 else 0
omit [Fintype σ] in
lemma hot_inj : Function.Injective (hot (σ := σ)) := by
  intro i j h
  by_contra e
  have H := congrFun h j
  simp [hot,e] at H

def addr (i : σ) (a : Cube ι) : Cube (σ ⊕ ι) := Sum.elim (hot i) a
def readReg (w : V (σ ⊕ ι)) (i : σ) : V ι := fun a => w (addr i a)
def pack (v : σ → V ι) : V (σ ⊕ ι) :=
  fun x => ∑ i, if hot i = x ∘ Sum.inl then v i (x ∘ Sum.inr) else 0
omit [Fintype ι] in
@[simp] lemma unpack (v : σ → V ι) (i : σ) (a : Cube ι) :
    pack v (addr i a) = v i a := by
  change (∑ j, if hot j = hot i then v j a else 0) = _
  simp [hot_inj.eq_iff]

omit [Fintype ι] in
@[simp] lemma unpack_reg (v : σ → V ι) (i : σ) : readReg (pack v) i = v i :=
  funext (unpack _ _)

lemma ev_eq {α : Type} [Fintype α] [DecidableEq α] (r : α → T) (w : V α) :
    ev r w = ∑ b, coeff r b * w b := by
  unfold ev
  congr 1
  ext; simp

def pair (i j : σ) : σ → T := fun l => if l = i ∨ l = j then 2 else 0
lemma pair_coeff (i j : σ) (ne : i ≠ j) (l : σ) :
    coeff (pair i j) (hot l) = if l = i ∨ l = j then 1 else 0 := by
  unfold coeff
  split_ifs with h
  · rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
    have E : ∏ x ∈ (univ.erase i).erase j, (binFactor (pair i j x) (hot l x) : ℚ) = 1 := by
      apply prod_eq_one
      intro x hx
      simp only [mem_erase] at hx
      rcases h with rfl|rfl <;>
        simp [pair,hot,hx.1,hx.2.1,Ne.symm hx.1,Ne.symm hx.2.1,binFactor]
    rw [E]
    norm_num [pair,binFactor]
  · push Not at h
    apply prod_eq_zero (mem_univ l)
    norm_num [pair,h.1,h.2,hot,binFactor]

lemma pair_ev (w : V (σ ⊕ ι)) (hw : ∀ x, x ∘ Sum.inl ∉ Set.range hot → w x = 0)
    (i j : σ) (ne : i ≠ j) (r : ι → T) :
    ev (Sum.elim (pair i j) r) w = ev r (readReg w i) + ev r (readReg w j) := by
  classical
  have hi : Function.Injective (fun y : σ × Cube ι => addr y.1 y.2) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (hot_inj (funext fun l => congrFun h (.inl l))) (funext fun l => congrFun h (.inr l))
  simp only [ev_eq]
  rw [← Fintype.sum_of_injective _ hi
    (fun y => (coeff (pair i j) (hot y.1) * coeff r y.2) * w (addr y.1 y.2)) (fun b => coeff (Sum.elim (pair i j) r) b * w b) ?_ ?_]
  · rw [Fintype.sum_prod_type, sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    simp only [pair_coeff i j ne]
    have aux (l : σ) : (if l = i ∨ l = j then (1:ℚ) else 0) * coeff r b * w (addr l b) =
        (if l = i then coeff r b * w (addr i b) else 0) +
        (if l = j then coeff r b * w (addr j b) else 0) := by
      by_cases a : l = i
      · simp [a,ne]
      by_cases c : l = j <;> simp [a,c,ne.symm]
    simp only [aux,sum_add_distrib,Fintype.sum_ite_eq',readReg]
  · intro x hx
    rw [hw x ?_,mul_zero]
    rintro ⟨i,hi'⟩
    exact hx ⟨(i,x ∘ Sum.inr), funext fun a => by
      cases a with
      | inl l => exact congrFun hi' l
      | inr l => rfl⟩
  · intro x
    simp [coeff,Fintype.prod_sum_type,addr]

omit [Fintype ι] in
lemma pack_off (v : σ → V ι) (x : Cube (σ ⊕ ι)) (hx : x ∘ Sum.inl ∉ Set.range hot) :
    pack v x = 0 := sum_eq_zero fun i _ => by split <;> first | rfl | exact False.elim (hx ⟨i,by assumption⟩)

lemma read_sum {v : σ → V ι} {w : V (σ ⊕ ι)} (h : Pres (pack v) w)
    (i j : σ) (ne : i ≠ j) (r : ι → T) (e : ev r (v i) + ev r (v j) = 0) :
    ev r (readReg w i) + ev r (readReg w j) = 0 := by
  have hw (x) (hx : x ∘ Sum.inl ∉ Set.range hot) : w x = 0 := by
    simpa using h (pt x) (by simpa using pack_off v x hx)
  rw [← pair_ev w hw i j ne]
  apply h
  rw [pair_ev _ (pack_off v) i j ne]
  simpa only [unpack_reg] using e

def both (v : σ → V ι) : σ × Bool → V ι := fun p => if p.2 then -v p.1 else v p.1
lemma read_tracks (v : σ → V ι) (w : V ((σ × Bool) ⊕ ι)) (h : Pres (pack (both v)) w) :
    Tracks v (fun i => readReg w (i,false)) := by
  intro i j r d hd h0
  have neg (l) : ev r (both v (l,true)) = -ev r (v l) := by
    simp [both,ev,mul_neg,sum_neg_distrib]
  rcases hd with rfl|rfl
  · have H (l) (hl : ev r (v l) = ev r (v j)) :=
      read_sum h (l,false) (j,true) (by simp) r (by rw [neg]; change ev r (v l) + _ = 0; rw [hl,add_neg_cancel])
    rw [one_mul] at h0 ⊢
    linarith [H i h0,H j rfl]
  · by_cases ne : i = j
    · subst j
      have z : ev r (v i) = 0 := by linarith
      have one (u : V ((σ × Bool) ⊕ ι)) :
          ev (Sum.elim (pt (hot (i,false))) r) u = ev r (readReg u (i,false)) := by
        classical
        rw [ev_eq,ev_eq,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
        simp only [coeff,Fintype.prod_sum_type]
        change (∑ a, ∑ b, coeff (pt (hot (i,false))) a * coeff r b * u (Sum.elim a b)) = _
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        simp only [coeff_pt,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,readReg,addr]
        rfl
      have H := h _ ((one _).trans (by simpa [both] using z))
      rw [one w] at H
      rw [H,mul_zero]
    · have H := read_sum h (i,false) (j,false) (by simp [ne]) r
        (show ev r (v i) + ev r (v j) = 0 by linarith)
      linarith

theorem compile (D : ℕ → ℕ) (hD : Spec79.Reference D) (v : σ → V ι)
    (i j : σ) (a b : Cube ι) (m : ℕ)
    (ha : v i a ≠ 0) (h : ∀ w, Tracks v w → w j b = (m:ℚ) * w i a) :
    m ≤ D (Fintype.card σ * 2 + Fintype.card ι + 1) := by
  classical
  have hn : 0 < Fintype.card ((σ × Bool) ⊕ ι) := Fintype.card_pos_iff.mpr ⟨.inl (i,true)⟩
  simpa using ratio hn D hD (pack (both v)) (addr (i,false) a) (addr (j,false) b) m
    (by simpa [both] using ha) (fun w hw => h _ (read_tracks _ w hw))
end Gamma
