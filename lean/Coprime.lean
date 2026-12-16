import Bridge79
namespace SmithMarkov
open Fiber75
variable {n : ℕ}

/-- A supported kernel table vanishing at v suffices for rigidity. The two
    coprime entries give an integral multiplier without a unit coordinate. -/
theorem circuit_of_anchor (a : Tab n) (u v : X n) (ha : ker a)
    (hv : a v ≠ 0) (cop : IsCoprime (a u) (a v))
    (rig : ∀ z : Tab n, ker z → (∀ x, a x = 0 → z x = 0) → z v = 0 → ∀ x, z x = 0) :
    primitiveCircuit a := by
  refine ⟨ha,fun h => hv (congrFun h v),?_⟩
  intro z hz h0
  let d : Tab n := fun x => a v * z x - z v * a x
  have hd : ker d := by
    intro i x
    have H := hz i x
    have G := ha i x
    unfold line at H G ⊢
    unfold d
    linear_combination a v * H - z v * G
  have cross (x) : a v * z x = z v * a x :=
    sub_eq_zero.mp (rig d hd (fun y hy => by simp [d,hy,h0 y hy])
      (by unfold d; ring) x)
  obtain ⟨t,ht⟩ := cop.symm.dvd_of_dvd_mul_right
    (show a v ∣ z v * a u from ⟨z u,(cross u).symm⟩)
  exact ⟨t,fun x => mul_left_cancel₀ hv (by rw [cross,ht,mul_assoc])⟩

theorem coprime_square (a : Tab n) (u v : X n) (ha : primitiveCircuit a)
    (_hu : a u ≠ 0) (hv : a v ≠ 0) (cop : IsCoprime (a u) (a v)) :
    ∃ (z : Tab (n+1)) (s t : X (n+1)), primitiveCircuit z ∧
      z s = a u ^ 2 ∧ z t = -(a v ^ 2) ∧ IsCoprime (z s) (z t) ∧
      2 * |a v| * norm1 a ≤ norm1 z := by
  obtain ⟨b,hb,bv,bu,bn⟩ := flipCircuit a u v ha
  let f : Tab n := fun x => a u * a x
  let g : Tab n := fun x => -(a v * b x)
  let e : Tab n := fun x => a v * b x - a u * a x
  let z := layers f g e
  have kz : ker z := by
    apply (split _).mpr
    constructor
    · intro x
      change a u * a x + -(a v * b x) + (a v * b x - a u * a x) = 0
      ring
    intro t i x
    have A := ha.1 i x
    have B := hb.1 i x
    unfold line at A B
    fin_cases t
    · change line f i x = 0
      unfold line f
      linear_combination a u * A
    · change line g i x = 0
      unfold line g
      linear_combination -a v * B
    · change line e i x = 0
      unfold line e
      linear_combination a v * B - a u * A
  have left : z (Fin.cons 0 u) = a u ^ 2 := (sq _).symm
  have right : z (Fin.cons 1 u) = -(a v ^ 2) := by
    change -(a v * b u) = _
    rw [bu,sq]
  have cp : IsCoprime (z (Fin.cons 0 u)) (z (Fin.cons 1 u)) := by
    rw [left,right]
    exact cop.pow.neg_right
  refine ⟨z,Fin.cons 0 u,Fin.cons 1 u,?_,left,right,cp,?_⟩
  · apply circuit_of_anchor _ _ _ kz (by rw [right]; exact neg_ne_zero.mpr (pow_ne_zero _ hv)) cp
    intro h kh sub ht
    obtain ⟨sum,ks⟩ := (split h).mp kh
    obtain ⟨r,hr⟩ := ha.2.2 _ (ks 0) (fun x hx => sub (Fin.cons 0 x)
      (show a u * a x = 0 by rw [hx,mul_zero]))
    obtain ⟨l,hl⟩ := hb.2.2 _ (ks 1) (fun x hx => sub (Fin.cons 1 x)
      (show -(a v * b x) = 0 by rw [hx,mul_zero,neg_zero]))
    have h2 : row h 2 v = 0 := sub (Fin.cons 2 v)
      (show a v * b v - a u * a v = 0 by rw [bv,mul_comm,sub_self])
    change row h 1 u = 0 at ht
    rw [hl,bu] at ht
    have l0 := (mul_eq_zero.mp ht).resolve_right hv
    have hsum := sum v
    rw [hr,hl,l0,zero_mul,h2,add_zero,add_zero] at hsum
    have r0 := (mul_eq_zero.mp hsum).resolve_right hv
    exact allRows h kh (by simp [hr,r0]) (by simp [hl,l0])
  · have H : norm1 g = |a v| * norm1 a := by
      conv_rhs => rw [← bn]
      simp only [norm1,g,abs_neg,abs_mul,Finset.mul_sum]
    have I : norm1 g ≤ norm1 f + norm1 e := by
      unfold norm1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      have h := abs_add_le (f x) (e x)
      rw [show f x + e x = -(g x) by unfold f e g; ring, abs_neg] at h
      exact h
    rw [triple]
    change 2 * |a v| * norm1 a ≤ norm1 f + norm1 g + norm1 e
    linarith

theorem forced_degree (D : ℕ → ℕ) (hD : Spec79.Reference D)
    (a : Tab n) (hn : 0 < n) (ha : primitiveCircuit a) : norm1 a ≤ (D (n+1) : ℤ) := by
  obtain ⟨p,q,h,hnorm,_⟩ := primitiveLift a hn ha
  obtain ⟨M,⟨kerM,joins⟩,bd⟩ := (hD n _).mp le_rfl
  have H (m) (hm : m ∈ M) : norm1 m ≤ 2 * (D (n+1) : ℤ) := by
    rw [Bridge79.norm_degree _ (kerM _ hm).2]
    exact_mod_cast Nat.mul_le_mul_left 2 (bd m hm)
  rcases h.2.2.2 _ ((Bridge79.path_iff M).mpr joins) with hmem|hmem
  · linarith [H _ hmem]
  · have e : norm1 (p-q) = norm1 (q-p) := by
      unfold norm1
      apply Finset.sum_congr rfl
      intro x _
      simp only [Pi.sub_apply,abs_sub_comm (p x)]
    linarith [H _ hmem]

theorem coprime_growth (D : ℕ → ℕ) (hD : Spec79.Reference D)
    (a : Tab n) (u v : X n) (hn : 0 < n) (ha : primitiveCircuit a)
    (hu : a u ≠ 0) (hv : a v ≠ 0) (cop : IsCoprime (a u) (a v)) (j : ℕ) :
    norm1 a * 2^j * |a v|^(2^j-1 : ℕ) ≤ (D (n+j+1) : ℤ) := by
  have step (i : ℕ) : ∃ (z : Tab (n+i)) (s t : X (n+i)), primitiveCircuit z ∧
      z s ≠ 0 ∧ z t ≠ 0 ∧ IsCoprime (z s) (z t) ∧ |z t| = |a v|^(2^i : ℕ) ∧
      norm1 a * 2^i * |a v|^(2^i-1 : ℕ) ≤ norm1 z := by
    induction i with
    | zero => exact ⟨a,u,v,ha,hu,hv,cop,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨z,s,t,hz,hs,ht,hc,he,hm⟩ := ih
      obtain ⟨w,p,q,hw,hp,hq,hc',hw'⟩ := coprime_square z s t hz hs ht hc
      refine ⟨w,p,q,hw,by rw [hp]; positivity,by rw [hq]; simp [ht],hc',?_,?_⟩
      · rw [hq,abs_neg,abs_pow,he,pow_succ (2:ℕ),pow_mul]
      apply le_trans _ hw'
      rw [he]
      apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * |a v|^(2^i : ℕ)))
      have E : 2^(i+1)-1 = 2^i + (2^i-1 : ℕ) := by
        rw [pow_succ]; have : 0 < 2^i := by positivity
        omega
      rw [E,pow_add,pow_succ (2:ℤ)]
      exact le_of_eq (by ring)
  obtain ⟨z,_,_,hz,_,_,_,_,hm⟩ := step j
  exact hm.trans (forced_degree D hD z (by omega) hz)

#print axioms circuit_of_anchor
#print axioms coprime_square
#print axioms forced_degree
#print axioms coprime_growth
end SmithMarkov
