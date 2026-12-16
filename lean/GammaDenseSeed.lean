import GammaDenseFrame
/-! Seed invariant, including relabelling a subface and signed transfer. -/
noncomputable section
namespace Gamma.Dense
open Fiber75 CircuitTransfer Finset
variable {X Y : Type} [Box X] [Box Y] [Fintype X] [Fintype Y]

def Rigid (v : X → ℚ) (a : X) := ∀ w, Keeps v w → w a = 0 → w = 0

def Seed (k s H : ℕ) :=
  ∃ (X : Type) (_ : Box X) (_ : Fintype X) (v : X → ℚ) (a b : X)
    (F : Finset (Ix X)) (i : Ix X),
  Fintype.card (Ix X) = k ∧ s ≤ F.card ∧ i ∈ F ∧ a ≠ b ∧
  (∀ j, j ≠ i → enc a j = enc b j) ∧ v a = 1 ∧ v b = H ∧ Rigid v a ∧
  ∀ x, (∀ j, j ∉ F → enc x j = enc a j) → x ≠ a → x ≠ b → v x = 0

lemma Rigid.prop {v : X → ℚ} {a : X} (h : Rigid v a) (e : v a = 1)
    (w) (hw : Keeps v w) (x) : w x = w a * v x := by
  let z := fun y => w y - w a * v y
  have hz : Keeps v z := by
    intro r hr eq
    simp only [z,mul_sub,sum_sub_distrib,hw _ hr eq,mul_left_comm (r _) (w a),← mul_sum,eq,
      mul_zero,sub_zero]
  exact sub_eq_zero.mp (congrFun (h z hz (by simp [z,e])) x)

private lemma align {I J : Type} [Fintype I] [Fintype J] (h : Fintype.card I = Fintype.card J)
    {F : Finset I} {G : Finset J} {i j} (hi : i ∈ F) (hj : j ∈ G) (hs : F.card ≤ G.card) :
    ∃ e : I ≃ J, e i = j ∧ ∀ l ∈ F, e l ∈ G := by
  classical
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq hs
  let f : (↥F) ≃ (↥S) := Fintype.equivOfCardEq (by simp [card])
  let g : {x // x ∉ F} ≃ {x // x ∉ S} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,Fintype.card_coe,h,card])
  let p := ((Equiv.sumCompl (· ∈ F)).symm.trans (Equiv.sumCongr f g)).trans (Equiv.sumCompl (· ∈ S))
  have mem (x) (hx : x ∈ F) : p x ∈ G := by
    apply sub
    simp only [p,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hx,Equiv.sumCongr_apply,
      Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact (f ⟨x,hx⟩).property
  refine ⟨p.trans (Equiv.swap (p i) j),by simp,fun x hx => ?_⟩
  simp only [Equiv.trans_apply]
  by_cases a : p x = p i
  · simpa only [a,Equiv.swap_apply_left] using hj
  by_cases b : p x = j
  · rw [b,Equiv.swap_apply_right]
    exact mem i hi
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  exact mem _ hx

private lemma valid_perm {f : Bit → ℚ} (h : Valid f) (p : Equiv.Perm Bit) :
    Valid (f ∘ p) := by
  have u : p 0 ≠ p 1 := p.injective.ne (by decide)
  simp only [Valid,Function.comp_apply] at h ⊢
  generalize p 0 = a, p 1 = b at *
  fin_cases a <;> fin_cases b <;> simp_all [add_comm]; tauto

omit [Fintype Y] in
lemma Seed.place {k s H : ℕ} (h : Seed k s H) (dim : Fintype.card (Ix X) = k)
    (a b : X) (F : Finset (Ix X)) (i : Ix X) (hi : i ∈ F) (size : F.card ≤ s)
    (ne : a ≠ b) (ab : ∀ l, l ≠ i → enc a l = enc b l) :
    ∃ v : X → ℚ, v a = 1 ∧ v b = H ∧ Rigid v a ∧
      ∀ x, (∀ j, j ∉ F → enc x j = enc a j) → x ≠ a → x ≠ b → v x = 0 := by
  classical
  obtain ⟨Y,byx,fy,v,u,z,G,j,dim',size',hj,uz,diff,V,W,rig,off⟩ := h
  obtain ⟨e,ei,em⟩ := align (dim.trans dim'.symm) hi hj (size.trans size')
  let p (l : Ix Y) := Equiv.swap (enc a (e.symm l)) (enc u l)
  let E : X ≃ Y := (((enc.trans (e.arrowCongr (Equiv.refl Bit))).trans
    (Equiv.piCongrRight p)).trans enc.symm)
  have he (x : X) (l) : enc (E x) l = p l (enc x (e.symm l)) := by
    simp [E,Pi.map]
  have ea : E a = u := enc.injective (funext fun l => by rw [he]; simp [p])
  have eo (x : X) (l) (q : enc x (e.symm l) = enc a (e.symm l)) :
      enc (E x) l = enc u l := by rw [he,q,← he,ea]
  have eb : E b = z := by
    have d (l) (hl : l ≠ j) : enc (E b) l = enc u l :=
      eo b l (ab _ (fun t => hl (by rw [← ei,← t,Equiv.apply_symm_apply]))).symm
    have t : enc (E b) j ≠ enc u j := by
      intro q
      exact ne (E.injective (ea.trans (enc.injective (funext fun l =>
        if h : l = j then h.symm ▸ q else d l h)).symm))
    have r : enc z j ≠ enc u j := fun q => uz (enc.injective (funext fun l =>
      if h : l = j then by rw [h,q] else diff l h))
    exact enc.injective (funext fun l => by
      by_cases hl : l = j
      · rw [hl]
        exact (show ∀ x y w : Bit, x ≠ w → y ≠ w → x = y by decide) _ _ _ t r
      rw [d l hl,diff l hl])
  refine ⟨v ∘ E,by simpa [ea],by simpa [eb],?_,?_⟩
  · intro w hw wa
    have kw : Keeps v (w ∘ E.symm) := by
      intro r hr eq
      have hr' : Row (r ∘ E) := by
        obtain ⟨f,hf,ef⟩ := hr
        refine ⟨fun l => f (e l) ∘ p (e l),fun l => valid_perm (hf _) _,fun x => ?_⟩
        rw [Function.comp_apply,ef,← Equiv.prod_comp e]
        simp only [he,Equiv.symm_apply_apply,Function.comp_apply]
      rw [← Equiv.sum_comp E]
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
      exact hw _ hr' (by simpa only [Function.comp_apply] using (Equiv.sum_comp E
        (fun y => r y * v y)).trans eq)
    have z0 := rig _ kw (by simp [← ea,wa])
    exact funext fun x => by simpa using congrFun z0 (E x)
  · intro x hx xa xb
    apply off _ _ (by rw [← ea]; exact E.injective.ne xa) (by rw [← eb]; exact E.injective.ne xb)
    exact fun l hl => eo _ _ (hx _ fun h => hl (by simpa using em _ h))

-- The checkerboard gain may become negative in binary coordinates.
-- Same extraction as GammaCore.ratio, taking absolute values at the end.
open private Gamma.extract from GammaCore in
private theorem signedRatio {ι : Type} [Fintype ι] (hn : 0 < Fintype.card ι)
    (D : ℕ → ℕ) (hD : Spec79.Reference D) (v : V ι) (a b : Cube ι) (m : ℕ)
    (ha : v a ≠ 0) (h : ∀ w, Pres v w → w b = (m:ℚ) * w a ∨ w b = -((m:ℚ) * w a)) :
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
  obtain ⟨c,hc,ca,hsub⟩ := Gamma.extract z _ kz za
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
  have eq : |c (R (pt b))| = (m:ℤ) * |c (R (pt a))| := by
    have H := h w pw
    unfold w at H
    have H' : c (R (pt b)) = (m:ℤ) * c (R (pt a)) ∨
        c (R (pt b)) = -((m:ℤ) * c (R (pt a))) := by exact_mod_cast H
    rcases H' with h|h <;> simp [h,abs_mul]
  have bound := SmithMarkov.forced_degree D hD _ hn hc
  have le : |c (R (pt b))| ≤ norm1 c := single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [eq] at le
  have one : 1 ≤ |c (R (pt a))| := by have := abs_pos.mpr ca; omega
  exact_mod_cast (le_trans (le_mul_of_one_le_right (Int.natCast_nonneg m) one) (le.trans bound))
lemma Seed.force {k s H : ℕ} (h : Seed k s H) (hk : 0 < k)
    (D : ℕ → ℕ) (hD : Spec79.Reference D) : H ≤ D (k+1) := by
  classical
  obtain ⟨X,bx,fx,v,a,b,_,_,dim,_,_,_,_,va,vb,rig,_⟩ := h
  subst k
  let y : V (Ix X) := fun t => parity (enc.symm t : X) * v (enc.symm t)
  have yp (x : X) : y (enc x) = parity x * v x := by simp [y]
  have nz (x : X) : parity x ≠ 0 := fun e => by simpa [e] using parity_sq x
  apply signedRatio hk D hD y (enc a) (enc b) H (by rw [yp,va,mul_one]; exact nz _)
  intro w hw
  let u := fun x : X => parity x * w (enc x)
  have ku : Keeps v u := by
    intro r hr e
    obtain ⟨t,c,et⟩ := normalize hr
    have aux (z : V (Ix X)) : ∑ x : X, coeff t (enc x) * z (enc x) = ev t z := by
      rw [ev_eq]; exact Equiv.sum_comp (enc (X := X)) (fun t' => coeff t t' * z t')
    simp only [et,test,mul_assoc,← mul_sum] at e ⊢
    by_cases hc : c = 0
    · simp [hc]
    have hy := hw t (by rw [← aux]; simp only [yp]; exact (mul_eq_zero.mp e).resolve_left hc)
    have cancel (x : X) : parity x * u x = w (enc x) := by unfold u; rw [← mul_assoc, parity_sq,one_mul]
    simp only [cancel,aux,hy,mul_zero]
  have eq := rig.prop va _ ku b
  simp only [u,vb] at eq
  have G : w (enc b) = (parity a * parity b) * (H * w (enc a)) := by
    calc
      _ = parity b * (parity b * w (enc b)) := by rw [← mul_assoc,parity_sq,one_mul]
      _ = _ := by rw [eq]; ring
  have E : (parity a * parity b)^2 = 1 := by rw [mul_pow,sq,sq,parity_sq,parity_sq,one_mul]
  rcases sq_eq_one_iff.mp E with e|e <;> simp [G,e]
end Gamma.Dense
