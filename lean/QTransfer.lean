import QLift
import QFrame
/- Transfer a signed rational box witness to the primitive integral lattice. -/
namespace GammaQ
open Finset
variable {B k s H : ℕ} {G : ℚ}

theorem box_transfer [NeZero B] {A : Type} [Box A B] [Fintype A]
    (dim : Fintype.card (Ix A) = k) (hk : 0 < k)
    (v : A → ℚ) (a b : A) (ha : v a = 1) (hb : |v b| = H)
    (rig : Rigid v a) : H ≤ minDegCap (B+1) (k+1) := by
  classical
  let e := Fintype.equivFinOfCardEq dim
  let E : A ≃ Cell B k := enc.trans (e.arrowCongr (Equiv.refl _))
  let R : (Ix A → Fin (B+1)) ≃ X B k := e.arrowCongr (Equiv.refl _)
  let eval (w : A → ℚ) (x : X B k) := ∑ j : Cell B k, (Bmat k x j : ℚ) * w (E.symm j)
  have he (r) (w : A → ℚ) :
      ∑ x, test r x * w x = eval w (R r) := by
    apply Fintype.sum_equiv E
    intro x
    rw [Equiv.symm_apply_apply]
    congr 1
    unfold test Bmat
    rw [Int.cast_prod]
    apply Fintype.prod_equiv e
    intro i
    simp [R,E]
  have pt (x) : eval v (binToX (E x)) = v x := by simp [eval,Bmat_bin]
  let q := eval v
  have hq : kerR q := Bmat_lift_kerR _
  let L := ∏ x, (q x).den
  have lp : 0 < L := prod_pos fun _ _ => Rat.den_pos _
  have intq (x) : ∃ z : ℤ, (z:ℚ) = (L:ℚ) * q x := by
    obtain ⟨d,hd⟩ := dvd_prod_of_mem (fun i => (q i).den) (mem_univ x)
    refine ⟨(d:ℤ) * (q x).num, ?_⟩
    unfold L
    rw [hd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm _ (d:ℚ),mul_assoc,Rat.den_mul_eq_num]
  choose z hz using intq
  have kz : kerZ z := by
    intro i x
    apply Int.cast_injective (α := ℚ)
    have h := hq i x
    unfold line at h ⊢
    simp only [Int.cast_sum,hz,← mul_sum,h,mul_zero,Int.cast_zero]
  let u := binToX (E a)
  have za : z u ≠ 0 := by
    intro eq
    have h := hz u
    rw [eq,Int.cast_zero,show q u = 1 from (pt a).trans ha,mul_one] at h
    exact (by positivity : (L:ℚ) ≠ 0) h.symm
  obtain ⟨c,hc,ca,hsub⟩ := extract z u kz za
  let w (x : A) := (c (binToX (E x)) : ℚ)
  have er (x) : eval w x = (c x : ℚ) := by
    have h := kerR_eq_Bmat (kerR_cast_rat hc.1) x
    simpa only [eval,w,Equiv.apply_symm_apply] using h.symm
  have kw : Keeps v w := by
    intro r hr eq
    obtain ⟨t,d,et⟩ := normalize hr
    simp only [et,mul_assoc,← mul_sum,he] at eq ⊢
    rcases mul_eq_zero.mp eq with h|h
    · rw [h,zero_mul]
    rw [er,show c (R t) = 0 from hsub _ (Int.cast_injective (α := ℚ)
      (by rw [hz,show q (R t) = 0 from h,mul_zero,Int.cast_zero]))]
    simp
  have eq := congrArg abs (rig.prop ha w kw b)
  rw [abs_mul,hb] at eq
  have h : |c (binToX (E b))| = |c u| * (H:ℤ) := by
    unfold w at eq
    exact_mod_cast eq
  have one : 1 ≤ |c u| := by have := abs_pos.mpr ca; omega
  have ne : (0 : Fin (B+1)) ≠ 1 := by
    have := NeZero.pos B
    intro h'
    have h'' := congrArg Fin.val h'
    simp [Nat.mod_eq_of_lt (by omega : 1 < B+1)] at h''
  have le : |c (binToX (E b))| ≤ norm1 c :=
    single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (mem_univ _)
  rw [h] at le
  exact_mod_cast (le_mul_of_one_le_left (Int.natCast_nonneg H) one).trans
    (le.trans (forced_degree ne c hk hc))

lemma Seed.force [NeZero B] (h : Seed B k s G) (hk : 0 < k) (hg : |G| = H) :
    H ≤ minDegCap (B+1) (k+1) := by
  obtain ⟨A,bx,fx,v,a,b,_,_,dim,_,_,_,_,va,vb,rig,_⟩ := h
  exact box_transfer dim hk v a b va (by rw [vb,hg]) rig

#print axioms box_transfer
#print axioms Seed.force
end GammaQ
