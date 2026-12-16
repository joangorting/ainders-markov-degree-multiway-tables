import SmithMarkovBounds

/- All variables in the lifting theorem are integral. No positivity is asserted. -/
namespace SmithMarkov
open Fiber75 CircuitTransfer Spec79
noncomputable section

def marginal (n : ℕ) : Tab (n+1) →ₗ[ℤ] Totals n where
  toFun := margin
  map_add' a b := by ext; simp [margin, Finset.sum_add_distrib]
  map_smul' c a := by ext; simp [margin, Finset.mul_sum]

/-- Restriction to the binary cube splits the kernel inclusion. -/
theorem binary_section (k : ℕ) (y : Bin k → ℤ) :
    (fun b => (parameterization k y).val (binToX b)) = y :=
  (parameterization k).left_inv y

/-- Integral coordinates consisting of binary entries and attainable margins. -/
def splitCoordinates (n : ℕ) :
    Tab (n+1) ≃ₗ[ℤ] (Bin (n+1) → ℤ) × LinearMap.range (marginal n) := by
  let f : Tab (n+1) →ₗ[ℤ] (Bin (n+1) → ℤ) × LinearMap.range (marginal n) :=
    LinearMap.prod
      { toFun := fun a b => a (binToX b)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
      (marginal n).rangeRestrict
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    have hm : margin a = margin b := congrArg (fun z => z.2.val) h
    have hk : ker (a-b) := (Bridge79.margin_iff _).mp (show marginal n (a-b) = 0 by
      rw [map_sub]; exact sub_eq_zero.mpr hm)
    have hz (u : Bin (n+1)) : (a-b) (binToX u) = 0 :=
      sub_eq_zero.mpr (congrArg (fun z => z.1 u) h)
    apply sub_eq_zero.mp
    funext x
    simpa [hz] using kerR_eq_Bmat (R := ℤ) (a := a-b) hk x
  · rintro ⟨y, m, a, rfl⟩
    let b := parameterization (n+1) (fun u => y u - a (binToX u))
    refine ⟨a + b.val, Prod.ext ?_ (Subtype.ext ?_)⟩
    · funext u
      change a (binToX u) + b.val (binToX u) = y u
      have hb : b.val (binToX u) = y u - a (binToX u) :=
        congrFun (binary_section _ _) u
      rw [hb]; ring
    · change marginal n (a + b.val) = marginal n a
      have hb : marginal n b.val = 0 := (Bridge79.margin_iff _).mpr b.property
      rw [map_add, hb, add_zero]

theorem marginal_rank (n : ℕ) :
    Module.finrank ℤ (LinearMap.range (marginal n)) = 3^(n+1) - 2^(n+1) := by
  have h := (splitCoordinates n).finrank_eq
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at h
  simp only [X, T, Bin, Fintype.card_fun, Fintype.card_fin] at h
  omega

/-- Saturation of the marginal image. Any positive multiple of integral
    margins realized by an integer table can be divided out integrally. -/
theorem integral_lifting {n d : ℕ} (hd : 0 < d) (m : Totals n)
    (a : Tab (n+1)) (h : margin a = (d : ℤ) • m) :
    ∃ b : Tab (n+1), margin b = m ∧ ∀ u, b (binToX u) = 0 := by
  let z := parameterization (n+1) (fun u => a (binToX u))
  let r := a - z.val
  have hr : marginal n r = (d : ℤ) • m := by
    have hz : marginal n z.val = 0 := (Bridge79.margin_iff _).mpr z.property
    rw [show r = a - z.val from rfl, map_sub, hz, sub_zero]; exact h
  have hb (u : Bin (n+1)) : r (binToX u) = 0 :=
    sub_eq_zero.mpr (congrFun (binary_section _ (fun v => a (binToX v))) u).symm
  have hk : kerR (fun x => (r x : ZMod d)) := by
    intro i x
    have hl : line r i x = (d : ℤ) * m i (i.removeNth x) := by
      rw [← Bridge79.indexed]
      exact congrFun (congrFun hr i) _
    have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd (line r i x) d).mpr
      ⟨_, hl⟩
    simpa [line] using ha
  have div (x) : (d : ℤ) ∣ r x := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [hb] using kerR_eq_Bmat hk x
  let b : Tab (n+1) := fun x => r x / d
  have eb : (d : ℤ) • b = r := by funext x; exact Int.mul_ediv_cancel' (div x)
  refine ⟨b, ?_, by intro u; simp [b, hb]⟩
  rw [← eb, map_smul] at hr
  funext i y
  exact mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega) (congrFun (congrFun hr i) y)

theorem unique_lifting {n d : ℕ} (hd : 0 < d) (m : Totals n)
    (a : Tab (n+1)) (h : margin a = (d : ℤ) • m) :
    ∃! b : Tab (n+1), margin b = m ∧ ∀ u, b (binToX u) = 0 := by
  obtain ⟨b,hb,h0⟩ := integral_lifting hd m a h
  refine ⟨b,⟨hb,h0⟩,fun c hc => (splitCoordinates n).injective ?_⟩
  exact Prod.ext (funext fun u => (hc.2 u).trans (h0 u).symm)
    (Subtype.ext (hc.1.trans hb.symm))

#print axioms unique_lifting
#print axioms marginal
#print axioms binary_section
#print axioms splitCoordinates
#print axioms marginal_rank
#print axioms integral_lifting
end
end SmithMarkov
