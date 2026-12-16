import QStep
import QTransfer

/- In one slot there is no ordinary context to keep outside the face.
   Only the tag and the end digit need to vary for a prefix read. -/
namespace GammaQ
open Finset

theorem six_pairs : Seed 3 12 7 (-262144) := by
  have h := step (B := 3) (by decide) 10 1 1 1 (-8)
    (by decide) (by decide) (by decide) (by decide) (Eight.padded (by decide))
  rw [show ReviewQ.count 3 10 1 1 1 = 6 by decide] at h
  norm_num at h
  exact h

private theorem short_tags : ∃ V : Q 3 1 → Letter 3 2 1 → ℚ, Tags V (-8) := by
  classical
  let I := Fin 1 × Unit ⊕ Helpers ⊕ Unit
  let i : Fin 2 × Unit ⊕ I := .inr (.inr (.inr ()))
  let j : Fin 2 × Unit ⊕ I := .inr (.inl (0,()))
  let F : Finset (Fin 2 × Unit ⊕ I) := {i,j}
  have size : F.card ≤ 6 := by
    exact (card_insert_le _ _).trans (by simp)
  have dim : Fintype.card (Ix (Letter 3 2 1)) = 9 := by
    change Fintype.card (Fin 2 × Unit ⊕ I) = _
    simp [I,Helpers]
  have h (t : Q 3 1) := (Eight.paddedAt (B := 3) (by decide) 5).place dim
    (mark t 0 0) (mark t 0 1) F i (by simp [F]) size
    (by simp [mark]) (by rintro (a|a|a|⟨⟩) e <;> first | rfl | exact (e rfl).elim)
  choose V hv using h
  refine ⟨V,fun t _ => ⟨(hv t).1,(hv t).2.1,(hv t).2.2.1,fun s ne b => ?_⟩⟩
  apply (hv t).2.2.2 _ _ (by simp [mark,ne]) (by simp [mark,ne])
  rintro (a|⟨a,⟨⟩⟩|a|⟨⟩) e
  · rfl
  · fin_cases a; exact (e (show j ∈ F by simp [F])).elim
  · rfl
  exact (e (show i ∈ F by simp [F])).elim

/-- A larger gain in the same dimension gives the finite numerical bound directly. -/
theorem four_thirteen : 8^18 ≤ minDegCap 4 13 := by
  obtain ⟨U,_,edge,pathU⟩ := nonzero (B := 3) (by decide) 2 (by decide)
  obtain ⟨T,_,_,pathT⟩ := nonzero (B := 3) (by decide) 1 (by decide)
  obtain ⟨V,hV⟩ := short_tags
  obtain ⟨R,v,hp,c,va,vb,cover⟩ := chain (by decide) edge pathU pathT (n := 1) (by decide) (-8) 1
  have dim : Fintype.card (Ix (Prefix 3 2 1 1 1)) = 12 := by
    change Fintype.card (Axes 2 1 1 1) = 12
    simp [Axes,Helpers]
  refine box_transfer dim (by decide) (build V v) (tip U T 0) (tip U T 1) ?_ ?_
    (complete hV hp (c.circuit cover _))
  · exact (build_zero ..).trans va
  rw [tip,build_zero,vb,level,show mult 3 2 1 1 1 = 18 by decide]
  norm_num

theorem review_bound : 2998124568 ≤ minDegCap 4 13 :=
  le_trans (by decide : 2998124568 ≤ 8^18) four_thirteen

#print axioms six_pairs
#print axioms four_thirteen
#print axioms review_bound
end GammaQ
