import GammaPath
import GammaWord
/-! Read the smaller side of the ratio as input at every vertex.
Two further registers connect alternate edges. -/
noncomputable section
namespace Gamma
open Fiber75 Finset

lemma pad_ratio {ι : Type} [Fintype ι] (hn : 0 < Fintype.card ι)
    (D : ℕ → ℕ) (hD : Spec79.Reference D) (v : V ι) (a b : Cube ι) (m d : ℕ)
    (ha : v a ≠ 0) (h : ∀ w, Pres v w → w b = (m:ℚ) * w a) :
    m ≤ D (d + Fintype.card ι + 1) := by
  classical
  let z : Cube (Fin d) := fun _ => 0
  let val (w : V (Fin d ⊕ ι)) : V ι := fun x => w (Sum.elim z x)
  let u : V (Fin d ⊕ ι) := fun x => v (x ∘ Sum.inr)
  have one (w : V (Fin d ⊕ ι)) (r : ι → T) :
      ev (Sum.elim (pt z) r) w = ev r (val w) := by
    rw [ev_eq,ev_eq,← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow _ _ _).symm, Fintype.sum_prod_type]
    simp only [coeff,Fintype.prod_sum_type]
    change (∑ a, ∑ b, coeff (pt z) a * coeff r b * w (Sum.elim a b)) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp only [coeff_pt,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
    rfl
  have pos : 0 < Fintype.card (Fin d ⊕ ι) := by simpa using Nat.add_pos_right d hn
  have hcard : d + Fintype.card ι = Fintype.card (Fin d ⊕ ι) := by simp
  rw [hcard]
  apply ratio pos D hD u (Sum.elim z a) (Sum.elim z b) m ha
  intro w hw
  apply h (val w)
  intro r hr
  rw [← one]
  exact hw _ ((one u r).trans hr)

variable {σ ι : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]

theorem serialize (lo high : Cube ι → σ) (m : Cube ι → ℕ)
    (gate : ∀ f : V ι, ∃ t : σ → V ι, (∀ a, t (lo a) a = f a) ∧
      (∀ a, t (high a) a = (m a : ℚ) * f a) ∧
      ∀ w, Tracks t w → ∀ a, w (high a) a = (m a : ℚ) * w (lo a) a)
    (D : ℕ → ℕ) (hD : Spec79.Reference D) (d : ℕ) :
    (∏ x, m x) ≤ D (d + ((Fintype.card σ + 2) * 2 + Fintype.card ι) + 1) := by
  classical
  let a : Cube ι := fun _ => 0
  obtain ⟨b,f,c,_,_,fa,_,path⟩ := walk_cube m a
  obtain ⟨t,tL,tH,law⟩ := gate f
  let buffer : Bool → V ι := fun q x => if c x = q then t (high x) x else - t (lo x) x
  let v : σ ⊕ Bool → V ι := Sum.elim t buffer
  have prop (w) (hw : Tracks v w) :
      w (.inl (high b)) b = ((∏ x, m x : ℕ):ℚ) * w (.inl (lo a)) a := by
    have H (x) : w (.inl (high x)) x = (m x : ℚ) * w (.inl (lo x)) x :=
      law _ (hw.pre Sum.inl) x
    rw [H]
    apply path (fun x => w (.inl (lo x)) x)
    intro x _ y _ near ne step
    obtain ⟨r,er⟩ := edge_row near
    have vx : v (.inr (c x)) x = t (high x) x := by simp [v,buffer]
    have vy : v (.inr (c x)) y = -t (lo y) y := by simp [v,buffer,ne.symm]
    have eq := hw.zero (.inr (c x)) r (by rw [er,vx,vy,tH,tL,step]; ring)
    have wx := hw.eq (.inr (c x)) (.inl (high x)) x vx
    have wy := hw (.inr (c x)) (.inl (lo y)) (pt y) (-1) (Or.inr rfl)
      (by rw [ev_pt,ev_pt,vy,neg_one_mul]; rfl)
    rw [ev_pt,ev_pt] at wy
    rw [er,wx,wy,H] at eq
    linarith
  let u := pack (both v)
  let p := addr ((Sum.inl (lo a) : σ ⊕ Bool),false) a
  let q := addr ((Sum.inl (high b) : σ ⊕ Bool),false) b
  have nz : u p ≠ 0 := by simp [u,p,both,v,tL,fa]
  have pos : 0 < Fintype.card (((σ ⊕ Bool) × Bool) ⊕ ι) := by simp
  have H := pad_ratio pos D hD u p q (∏ x, m x) d nz fun w hw => prop _ (read_tracks _ w hw)
  simpa using H

def Mscore (i j : A) (n) := ∑ x : Fin n → A, (score i j x).natAbs

theorem serial_bound (D : ℕ → ℕ) (hD : Spec79.Reference D) :
    ∃ (i j : A) (C : ℕ), i ≠ j ∧ ∀ n d, 2 ^ Mscore i j n ≤ D (4*n + C + d) := by
  obtain ⟨i,j,ne,σ,inst,s,t,gate⟩ := word
  refine ⟨i,j,(Fintype.card σ + 2) * 2 + 1,ne,?_⟩
  intro n d
  let z (x : Cube (Ax n)) := score i j (blocks n x)
  let lo (x) := if 0 ≤ z x then s else t
  let hi (x) := if 0 ≤ z x then t else s
  let m (x) : ℕ := 2 ^ (z x).natAbs
  have swap (x) (u v : ℚ) (e : v = (2:ℚ) ^ z x * u) :
      (if 0 ≤ z x then v else u) = (m x : ℚ) * (if 0 ≤ z x then u else v) := by
    simp only [m,Nat.cast_pow,Nat.cast_ofNat]
    split <;> rename_i h
    · rw [e,← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    rw [e,← zpow_natCast,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),← mul_assoc,
      ← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0),neg_add_cancel,zpow_zero,one_mul]
  have H : ∀ f : V (Ax n), ∃ r : σ → V (Ax n), (∀ a, r (lo a) a = f a) ∧
      (∀ a, r (hi a) a = (m a : ℚ) * f a) ∧
      ∀ w, Tracks r w → ∀ a, w (hi a) a = (m a : ℚ) * w (lo a) a := by
    intro f
    let x : V (Ax n) := fun a => if 0 ≤ z a then f a else f a / (2:ℚ)^z a
    obtain ⟨r,rs,rt,hg⟩ := gate n x
    have E (w : σ → V (Ax n)) (hw : w t = run (scale i j) n (w s)) (a) :
        w (hi a) a = (m a : ℚ) * w (lo a) a := by
      have q := swap a (w s a) (w t a) (by rw [hw,scale_run])
      unfold hi lo
      split <;> rename_i h <;> simpa [h] using q
    have L (a) : r (lo a) a = f a := by
      unfold lo
      split <;> rename_i h
      · simp [rs,x,h]
      rw [rt,scale_run]
      change (2:ℚ) ^ z a * x a = _
      simp [x,h]
      field_simp
    exact ⟨r,L,fun a => (E r (by rw [rs,rt]) a).trans (by rw [L]),fun w hw => E w (hg w hw)⟩
  have P := serialize lo hi m H D hD d
  have prod : (∏ x, m x) = 2 ^ Mscore i j n := by
    unfold m Mscore z
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp (blocks n) (fun x => (score i j x).natAbs)]
  rw [prod,show Fintype.card (Ax n) = n*4 by simp [Ax]] at P
  convert P using 2
  omega
end Gamma
