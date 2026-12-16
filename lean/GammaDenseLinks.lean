import GammaDenseWire
/-! Slot changes and the exposed edge. Index the ordinary tail by the
number of leading output letters. -/
noncomputable section
namespace Gamma.Dense
open Bulk
variable {u r d n : ℕ} {l k : Fin n} {U : Q u} {T : Q r}

def bridge (U : Q u) (T : Q r) (l k : Fin n) : Layer u r d n :=
  (sw k.val,0,fun j => if j = l then mark T 0 1 else
    if j = k then mark T 0 0 else pattern U T l.val j)
def plain (U : Q u) (T : Q r) (b : Bit) (j : ℕ) : Layer u r d n :=
  (b,0,pattern U T j)

lemma leftLink (edge : Edge 0 U) (next : k.val = l.val+1) :
    Edge (last U T l : Layer u r d n) (bridge U T l k) := by
  have ne : k ≠ l := by omega
  unfold last pos corner bridge
  simp only [next]
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot k
  · rw [fill_ne _ _ ne]
    simp only [ne,drop,pattern,not_lt.mpr (by omega : l.val ≤ k.val)]
    exact edge.symm.left _
  intro i hi
  by_cases e : i = l
  · simp [e]
  rw [fill_ne _ _ e]; simp [e,hi,drop]

lemma rightLink (edge : Edge 0 U) (next : k.val = l.val+1) :
    Edge (bridge U T l k : Layer u r d n) (first U T k) := by
  have ne : l ≠ k := by omega
  unfold first pos corner bridge
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot l
  · rw [fill_ne _ _ ne]
    simp only [drop,pattern,show l.val < k.val by omega]
    exact edge.left _
  intro i hi
  by_cases e : i = k
  · simp [e,Ne.symm ne]
  rw [fill_ne _ _ e]
  have lt : i.val < k.val ↔ i.val < l.val := by omega
  simp only [hi,e,ite_false,drop,pattern,lt]

lemma startLink (edge : Edge 0 U) (hl : l.val = 0) :
    Edge (plain U T 0 0 : Layer u r d n) (first U T l) := by
  unfold plain first pos corner
  simp only [hl,show sw 0 = 0 from rfl]
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot l
  · rw [fill_at]
    simp only [pattern,Nat.not_lt_zero,ite_false]
    exact edge.symm.left _
  exact fun i hi => by rw [fill_ne _ _ hi]; rfl

lemma endLink (edge : Edge 0 U) (hl : l.val+1 = n) :
    Edge (last U T l : Layer u r d n) (plain U T (sw n) n) := by
  unfold plain last pos corner
  simp only [hl]
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot l
  · rw [fill_at]
    simp only [pattern,l.isLt,ite_true]
    exact edge.left _
  intro i hi
  rw [fill_ne _ _ hi]
  simp [drop,pattern,show i.val < l.val by omega,i.isLt]

lemma tailLink (U : Q u) (T : Q r) (j : ℕ) (hj : j < n) :
    Edge (plain U T 0 (j+1) : Layer u r d n) (plain U T 0 j) := by
  apply Edge.right
  apply Edge.right
  apply Edge.atSlot ⟨j,hj⟩
  · exact (((bitEdge _ _).right _).right _).right _
  intro i hi
  have hij : i.val ≠ j := fun eq => hi (Fin.ext eq)
  have e : i.val < j+1 ↔ i.val < j := by omega
  simp [pattern,e]

lemma pos_face (l : Fin n) (x : Site u r d l) (h b) :
    ((pos l x h b).2.2 l).1 = 0 := by simp [pos,mark]

lemma bridge_faces (U : Q u) (T : Q r) (l k : Fin n) (d : ℕ) :
    ((bridge U T l k : Layer u r d n).2.2 l).1 = 0 ∧
    ((bridge U T l k : Layer u r d n).2.2 k).1 = 0 := by
  by_cases e : k = l <;> simp [bridge,e,mark]

lemma separate {i : Fin n} {x : Site u r d i} (hx : Good x) (h b)
    (next : k.val = l.val+1) : pos i x h b ≠ bridge U T l k := by
  intro e
  have unique (j) (hj : ((bridge U T l k : Layer u r d n).2.2 j).1 = 0) : j = i := by
    by_contra ne
    rw [← e] at hj
    simp only [pos,fill_ne _ _ ne] at hj
    exact hx.2 ⟨j,ne⟩ hj
  obtain ⟨a,c⟩ := bridge_faces U T l k d
  have := unique _ a
  have := unique _ c
  omega

lemma bridge_index (hu : U ≠ 0) {i j : Fin n}
    (e : (bridge U T l k : Layer u r d n) = bridge U T i j) : l = i := by
  have E := congrArg (fun z : Layer u r d n => z.2.2 l) e
  by_contra ne
  by_cases h : l = j <;> simp [bridge,mark,ne,h,pattern,ordinary,Ne.symm hu] at E
  exact ne (h.trans E)

lemma plain_pos (hu : U ≠ 0) (c j) (x : Site u r d l) (h b) :
    plain U T c j ≠ pos l x h b := by
  intro e
  have H := pos_face l x h b
  rw [← e] at H
  exact hu H

lemma plain_bridge (hu : U ≠ 0) (c j) (l k : Fin n) :
    (plain U T c j : Layer u r d n) ≠ bridge U T l k := by
  intro e
  have H := (bridge_faces U T l k d).1
  rw [← e] at H
  exact hu H

lemma plain_ne (hn : 0 < n) (c j) (hj : 0 < j) :
    (plain U T 0 0 : Layer u r d n) ≠ plain U T c j := by
  intro e
  have H := congrArg (fun z : Layer u r d n => (z.2.2 ⟨0,hn⟩).2.2.2) e
  simp [plain,pattern,ordinary,hj] at H
end Gamma.Dense
