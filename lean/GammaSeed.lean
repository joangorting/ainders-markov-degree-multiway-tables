import GammaPack
/-! Place the 8 and 1 of Paper 11's seed at binary vertices, in both
orders. The associated rational table is determined by its zeros and its 8. -/
noncomputable section
namespace Gamma
open Fiber75 CircuitTransfer Finset

lemma seedPair : ∃ (i j : Cube (Fin 4)) (a b : Tab 4), i ≠ j ∧
    primitiveCircuit a ∧ a (pt i) = 8 ∧ a (pt j) = 1 ∧
    primitiveCircuit b ∧ b (pt j) = 8 ∧ b (pt i) = 1 := by
  obtain ⟨f,u,v,hf,hv,_⟩ := seed
  have move : ∀ x y : T, ∃ c d : Bit, ∃ z : T,
      Equiv.swap z 2 c.castSucc = x ∧ Equiv.swap z 2 d.castSucc = y := by decide +kernel
  choose i j z h using fun l => move (v l) (u l)
  let e (l) := Equiv.swap (z l) 2
  let p : X 4 ≃ X 4 := Equiv.piCongrRight e
  have pi : p (pt i) = v := funext fun l => (h l).1
  have pj : p (pt j) = u := funext fun l => (h l).2
  have inv (x : X 4) : p (p x) = x := funext fun l => Equiv.swap_apply_self _ _ _
  have perm (g : Tab 4) (hg : ker g) : ker (g ∘ p) := by
    intro l x
    have H (t : T) : p (Function.update x l t) = Function.update (p x) l (e l t) := by
      funext a
      change e a (Function.update x l t a) = _
      by_cases al : a = l
      · subst a; simp
      simp only [Function.update_of_ne al]
      rfl
    have G (w : Tab 4) (y : X 4) : line w l y = ∑ t : T, w (Function.update y l t) := by
      simp [line, Fin.sum_univ_succ, add_assoc]
    rw [G]
    simp only [Function.comp_apply,H]
    rw [Equiv.sum_comp (e l) (fun t => g (Function.update (p x) l t)), ← G]
    exact hg _ _
  have fi : (f ∘ p) (pt i) = 8 := by rw [Function.comp_apply,pi,hv]
  have fj : (f ∘ p) (pt j) = 1 := by rw [Function.comp_apply,pj,hf.2.1]
  have pc : primitiveCircuit (f ∘ p) := by
    refine ⟨perm f hf.1,fun e => by rw [e] at fj; simp at fj,?_⟩
    intro w hw h0
    obtain ⟨t,ht⟩ := (ofRigid hf).2.2 _ (perm w hw)
      (fun x hx => h0 (p x) (by rwa [Function.comp_apply,inv]))
    exact ⟨t,fun x => by simpa [inv] using ht (p x)⟩
  obtain ⟨b,hb,bi,bj,_⟩ := flipCircuit _ (pt j) (pt i) pc
  exact ⟨i,j,_,b,fun e => by rw [e,fj] at fi; contradiction,pc,fi,fj,hb,bj.trans fi,bi.trans fj⟩

def res (a : Tab 4) : V (Fin 4) := fun b => a (pt b)
lemma res_ev (a : Tab 4) (ha : ker a) (r : X 4) : ev r (res a) = a r := by
  have h := kerR_eq_Bmat (a := a) (R := ℤ) ha r
  conv_rhs => rw [h]
  rw [ev_eq]
  simp only [Int.cast_sum,Int.cast_mul,Bmat,Int.cast_prod,coeff]
  rfl

lemma separating (a : Tab 4) (ha : primitiveCircuit a) (i : Cube (Fin 4)) (hi : a (pt i) = 8)
    (v : V (Fin 4)) (hv : v i = 0) (h : ∀ r, a r = 0 → ev r v = 0) : v = 0 := by
  let q := fun r => ev r v
  have kq : kerR q := by
    have E : q = fun r => ∑ b, (Bmat 4 r b : ℚ) * v b := by
      funext r
      unfold q
      rw [ev_eq]
      simp only [Bmat,Int.cast_prod,coeff]
    rw [E]
    exact Bmat_lift_kerR _
  let L := ∏ x, (q x).den
  have lp : 0 < L := prod_pos fun _ _ => Rat.den_pos _
  have intq (x) : ∃ z : ℤ, (z:ℚ) = (L:ℚ) * q x := by
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun j => (q j).den) (mem_univ x)
    refine ⟨(d:ℤ) * (q x).num, ?_⟩
    unfold L
    rw [hd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (d:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose z hz using intq
  have kz : ker z := by
    intro l x
    apply Int.cast_injective (α := ℚ)
    simp only [line,Int.cast_add,hz,← mul_add,kq l x,mul_zero,Int.cast_zero]
  have z0 (x) (hx : q x = 0) : z x = 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [hz,hx,mul_zero,Int.cast_zero]
  obtain ⟨t,ht⟩ := ha.2.2 z kz fun x hx => z0 x (h x hx)
  have he := ht (pt i)
  rw [z0 _ (by simp [q,hv]), hi] at he
  have tt : t = 0 := by omega
  funext b
  have H := hz (pt b)
  rw [ht,tt,zero_mul,Int.cast_zero] at H
  simpa [q] using (mul_eq_zero.mp H.symm).resolve_left (by positivity)
end Gamma
