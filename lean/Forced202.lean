import Coprime
/- Adapted from FiberCert Seed75, Proof75 and UpperBound75 (MIT, FIBERCERT_LICENSE).
   Regenerate with scripts/derive_forced.py. The new table is checked inside Lean. -/
namespace SmithMarkov
open Fiber75
set_option maxHeartbeats 6000000

private def a : Tab 4 := fun x =>
  (![![![![-6,6,0],![5,-2,-3],![1,-4,3]],
    ![![2,0,-2],![-1,-2,3],![-1,2,-1]],
    ![![4,-6,2],![-4,4,0],![0,2,-2]]],
    ![![![2,-5,3],![-5,5,0],![3,0,-3]],
    ![![-2,-1,3],![0,3,-3],![2,-2,0]],
    ![![0,6,-6],![5,-8,3],![-5,2,3]]],
    ![![![4,-1,-3],![0,-3,3],![-4,4,0]],
    ![![0,1,-1],![1,-1,0],![-1,0,1]],
    ![![-4,0,4],![-1,4,-3],![5,-4,-1]]]] : T → T → T → T → ℤ) (x 0) (x 1) (x 2) (x 3)

private lemma decomp (x : X 4) : ![x 0,x 1,x 2,x 3] = x := by
  funext i
  fin_cases i <;> rfl

private lemma zero : ker a := by
  have E : ∀ (i : Fin 4) (b c d e : Fin 3), line a i ![b,c,d,e] = 0 := by
    decide +kernel
  intro i x
  simpa only [decomp] using E i (x 0) (x 1) (x 2) (x 3)

private lemma sumStep {n : ℕ} (f : X (n+1) → ℤ) :
    (∑ x, f x) = ∑ t : T, ∑ x : X n, f (Fin.cons t x) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => T)) f, Fintype.sum_prod_type]
  rfl

private lemma mass : norm1 a = 202 := by
  unfold norm1
  simp only [sumStep, Fintype.sum_unique, Fin.sum_univ_succ]
  decide +kernel


private lemma l0 (z : Tab 4) (hz : ker z) (b c d e : T) :
    z ![0,c,d,e] + z ![1,c,d,e] + z ![2,c,d,e] = 0 := by
  have h := hz 0 ![b,c,d,e]
  unfold line at h
  rw [show Function.update (![b,c,d,e] : X 4) 0 0 = ![0,c,d,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 0 1 = ![1,c,d,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 0 2 = ![2,c,d,e] by funext i; fin_cases i <;> rfl] at h
  exact h

private lemma l1 (z : Tab 4) (hz : ker z) (b c d e : T) :
    z ![b,0,d,e] + z ![b,1,d,e] + z ![b,2,d,e] = 0 := by
  have h := hz 1 ![b,c,d,e]
  unfold line at h
  rw [show Function.update (![b,c,d,e] : X 4) 1 0 = ![b,0,d,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 1 1 = ![b,1,d,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 1 2 = ![b,2,d,e] by funext i; fin_cases i <;> rfl] at h
  exact h

private lemma l2 (z : Tab 4) (hz : ker z) (b c d e : T) :
    z ![b,c,0,e] + z ![b,c,1,e] + z ![b,c,2,e] = 0 := by
  have h := hz 2 ![b,c,d,e]
  unfold line at h
  rw [show Function.update (![b,c,d,e] : X 4) 2 0 = ![b,c,0,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 2 1 = ![b,c,1,e] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 2 2 = ![b,c,2,e] by funext i; fin_cases i <;> rfl] at h
  exact h

private lemma l3 (z : Tab 4) (hz : ker z) (b c d e : T) :
    z ![b,c,d,0] + z ![b,c,d,1] + z ![b,c,d,2] = 0 := by
  have h := hz 3 ![b,c,d,e]
  unfold line at h
  rw [show Function.update (![b,c,d,e] : X 4) 3 0 = ![b,c,d,0] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 3 1 = ![b,c,d,1] by funext i; fin_cases i <;> rfl] at h
  rw [show Function.update (![b,c,d,e] : X 4) 3 2 = ![b,c,d,2] by funext i; fin_cases i <;> rfl] at h
  exact h

theorem seed202 : ∃ (a : Tab 4) (u v : X 4),
    rigid a u ∧ |a v| = 8 ∧ norm1 a = 202 := by
  refine ⟨a,![0,0,2,0],![1,2,1,1],⟨zero,by decide,?_⟩,by decide,mass⟩
  intro z hz h0 h1
  have p23 : z ![0,2,1,2] = 0 := h0 ![0,2,1,2] (by decide)
  have p32 : z ![1,0,1,2] = 0 := h0 ![1,0,1,2] (by decide)
  have p63 : z ![2,1,0,0] = 0 := h0 ![2,1,0,0] (by decide)
  have p10 : z ![0,1,0,1] = 0 := h0 ![0,1,0,1] (by decide)
  have p73 : z ![2,2,0,1] = 0 := h0 ![2,2,0,1] (by decide)
  have p39 : z ![1,1,1,0] = 0 := h0 ![1,1,1,0] (by decide)
  have p45 : z ![1,2,0,0] = 0 := h0 ![1,2,0,0] (by decide)
  have p70 : z ![2,1,2,1] = 0 := h0 ![2,1,2,1] (by decide)
  have p57 : z ![2,0,1,0] = 0 := h0 ![2,0,1,0] (by decide)
  have p68 : z ![2,1,1,2] = 0 := h0 ![2,1,1,2] (by decide)
  have p2 : z ![0,0,0,2] = 0 := h0 ![0,0,0,2] (by decide)
  have p34 : z ![1,0,2,1] = 0 := h0 ![1,0,2,1] (by decide)
  have p44 : z ![1,1,2,2] = 0 := h0 ![1,1,2,2] (by decide)
  have p24 : z ![0,2,2,0] = 0 := h0 ![0,2,2,0] (by decide)
  have p62 : z ![2,0,2,2] = 0 := h0 ![2,0,2,2] (by decide)
  have e23_0 := l0 z hz 0 2 1 2
  have e32_1 := l1 z hz 1 0 1 2
  have e38_2 := l2 z hz 1 1 0 2
  have e15_0 := l0 z hz 0 1 2 0
  have e6_1 := l1 z hz 0 0 2 0
  have e62_1 := l1 z hz 2 0 2 2
  have e65_2 := l2 z hz 2 1 0 2
  have e75_3 := l3 z hz 2 2 1 0
  have e57_1 := l1 z hz 2 0 1 0
  have e63_2 := l2 z hz 2 1 0 0
  have e73_2 := l2 z hz 2 2 0 1
  have e25_0 := l0 z hz 0 2 2 1
  have e24_3 := l3 z hz 0 2 2 0
  have e20_2 := l2 z hz 0 2 0 2
  have e2_1 := l1 z hz 0 0 0 2
  have e11_0 := l0 z hz 0 1 0 2
  have e34_1 := l1 z hz 1 0 2 1
  have e42_3 := l3 z hz 1 1 2 0
  have p6 : z ![0,0,2,0] = 0 := h1
  have p80 : z ![2,2,2,2] = 0 := by
    linear_combination (-1) * e23_0 + (1) * e32_1 + (-1) * p32 + (-1) * e38_2 + (-1) * e15_0 + (1) * e6_1 + (-1) * h1 + (1) * e62_1 + (-1) * p62 + (-1) * p63 + (-1) * e65_2 + (1) * p68 + (1) * e75_3 + (-1) * e57_1 + (1) * p57 + (1) * e63_2 + (-1) * e73_2 + (1) * p73 + (1) * e25_0 + (-1) * e24_3 + (1) * e20_2 + (-1) * e2_1 + (1) * p2 + (1) * e11_0 + (-1) * e34_1 + (1) * p34 + (1) * e42_3
  have p15 : z ![0,1,2,0] = 0 := by
    simpa only [p6,p24,zero_add,add_zero] using l1 z hz 0 0 2 0
  have p71 : z ![2,1,2,2] = 0 := by
    simpa only [p62,p80,zero_add,add_zero] using l1 z hz 2 0 2 2
  have p65 : z ![2,1,0,2] = 0 := by
    simpa only [p68,p71,zero_add,add_zero] using l2 z hz 2 1 0 2
  have p64 : z ![2,1,0,1] = 0 := by
    simpa only [p63,p65,zero_add,add_zero] using l3 z hz 2 1 0 0
  have p69 : z ![2,1,2,0] = 0 := by
    simpa only [p70,p71,zero_add,add_zero] using l3 z hz 2 1 2 0
  have p37 : z ![1,1,0,1] = 0 := by
    simpa only [p10,p64,zero_add,add_zero] using l0 z hz 0 1 0 1
  have p42 : z ![1,1,2,0] = 0 := by
    simpa only [p15,p69,zero_add,add_zero] using l0 z hz 0 1 2 0
  have p17 : z ![0,1,2,2] = 0 := by
    simpa only [p44,p71,zero_add,add_zero] using l0 z hz 0 1 2 2
  have p55 : z ![2,0,0,1] = 0 := by
    simpa only [p64,p73,zero_add,add_zero] using l1 z hz 2 0 0 1
  have p36 : z ![1,1,0,0] = 0 := by
    simpa only [p39,p42,zero_add,add_zero] using l2 z hz 1 1 0 0
  have p66 : z ![2,1,1,0] = 0 := by
    simpa only [p63,p69,zero_add,add_zero] using l2 z hz 2 1 0 0
  have p67 : z ![2,1,1,1] = 0 := by
    simpa only [p64,p70,zero_add,add_zero] using l2 z hz 2 1 0 1
  have p16 : z ![0,1,2,1] = 0 := by
    simpa only [p15,p17,zero_add,add_zero] using l3 z hz 0 1 2 0
  have p38 : z ![1,1,0,2] = 0 := by
    simpa only [p36,p37,zero_add,add_zero] using l3 z hz 1 1 0 0
  have p43 : z ![1,1,2,1] = 0 := by
    simpa only [p42,p44,zero_add,add_zero] using l3 z hz 1 1 2 0
  have p9 : z ![0,1,0,0] = 0 := by
    simpa only [p36,p63,zero_add,add_zero] using l0 z hz 0 1 0 0
  have p11 : z ![0,1,0,2] = 0 := by
    simpa only [p38,p65,zero_add,add_zero] using l0 z hz 0 1 0 2
  have p12 : z ![0,1,1,0] = 0 := by
    simpa only [p39,p66,zero_add,add_zero] using l0 z hz 0 1 1 0
  have p20 : z ![0,2,0,2] = 0 := by
    simpa only [p2,p11,zero_add,add_zero] using l1 z hz 0 0 0 2
  have p27 : z ![1,0,0,0] = 0 := by
    simpa only [p36,p45,zero_add,add_zero] using l1 z hz 1 0 0 0
  have p52 : z ![1,2,2,1] = 0 := by
    simpa only [p34,p43,zero_add,add_zero] using l1 z hz 1 0 2 1
  have p75 : z ![2,2,1,0] = 0 := by
    simpa only [p57,p66,zero_add,add_zero] using l1 z hz 2 0 1 0
  have p13 : z ![0,1,1,1] = 0 := by
    simpa only [p10,p16,zero_add,add_zero] using l2 z hz 0 1 0 1
  have p14 : z ![0,1,1,2] = 0 := by
    simpa only [p11,p17,zero_add,add_zero] using l2 z hz 0 1 0 2
  have p26 : z ![0,2,2,2] = 0 := by
    simpa only [p20,p23,zero_add,add_zero] using l2 z hz 0 2 0 2
  have p40 : z ![1,1,1,1] = 0 := by
    simpa only [p37,p43,zero_add,add_zero] using l2 z hz 1 1 0 1
  have p41 : z ![1,1,1,2] = 0 := by
    simpa only [p38,p44,zero_add,add_zero] using l2 z hz 1 1 0 2
  have p25 : z ![0,2,2,1] = 0 := by
    simpa only [p24,p26,zero_add,add_zero] using l3 z hz 0 2 2 0
  have p79 : z ![2,2,2,1] = 0 := by
    simpa only [p25,p52,zero_add,add_zero] using l0 z hz 0 2 2 1
  have p53 : z ![1,2,2,2] = 0 := by
    simpa only [p26,p80,zero_add,add_zero] using l0 z hz 0 2 2 2
  have p5 : z ![0,0,1,2] = 0 := by
    simpa only [p14,p23,zero_add,add_zero] using l1 z hz 0 0 1 2
  have p7 : z ![0,0,2,1] = 0 := by
    simpa only [p16,p25,zero_add,add_zero] using l1 z hz 0 0 2 1
  have p8 : z ![0,0,2,2] = 0 := by
    simpa only [p17,p26,zero_add,add_zero] using l1 z hz 0 0 2 2
  have p50 : z ![1,2,1,2] = 0 := by
    simpa only [p32,p41,zero_add,add_zero] using l1 z hz 1 0 1 2
  have p35 : z ![1,0,2,2] = 0 := by
    simpa only [p44,p53,zero_add,add_zero] using l1 z hz 1 0 2 2
  have p61 : z ![2,0,2,1] = 0 := by
    simpa only [p70,p79,zero_add,add_zero] using l1 z hz 2 0 2 1
  have p29 : z ![1,0,0,2] = 0 := by
    simpa only [p32,p35,zero_add,add_zero] using l2 z hz 1 0 0 2
  have p47 : z ![1,2,0,2] = 0 := by
    simpa only [p50,p53,zero_add,add_zero] using l2 z hz 1 2 0 2
  have p58 : z ![2,0,1,1] = 0 := by
    simpa only [p55,p61,zero_add,add_zero] using l2 z hz 2 0 0 1
  have p76 : z ![2,2,1,1] = 0 := by
    simpa only [p73,p79,zero_add,add_zero] using l2 z hz 2 2 0 1
  have p28 : z ![1,0,0,1] = 0 := by
    simpa only [p27,p29,zero_add,add_zero] using l3 z hz 1 0 0 0
  have p33 : z ![1,0,2,0] = 0 := by
    simpa only [p34,p35,zero_add,add_zero] using l3 z hz 1 0 2 0
  have p46 : z ![1,2,0,1] = 0 := by
    simpa only [p45,p47,zero_add,add_zero] using l3 z hz 1 2 0 0
  have p51 : z ![1,2,2,0] = 0 := by
    simpa only [p52,p53,zero_add,add_zero] using l3 z hz 1 2 2 0
  have p59 : z ![2,0,1,2] = 0 := by
    simpa only [p57,p58,zero_add,add_zero] using l3 z hz 2 0 1 0
  have p60 : z ![2,0,2,0] = 0 := by
    simpa only [p61,p62,zero_add,add_zero] using l3 z hz 2 0 2 0
  have p77 : z ![2,2,1,2] = 0 := by
    simpa only [p75,p76,zero_add,add_zero] using l3 z hz 2 2 1 0
  have p78 : z ![2,2,2,0] = 0 := by
    simpa only [p79,p80,zero_add,add_zero] using l3 z hz 2 2 2 0
  have p1 : z ![0,0,0,1] = 0 := by
    simpa only [p28,p55,zero_add,add_zero] using l0 z hz 0 0 0 1
  have p56 : z ![2,0,0,2] = 0 := by
    simpa only [p2,p29,zero_add,add_zero] using l0 z hz 0 0 0 2
  have p19 : z ![0,2,0,1] = 0 := by
    simpa only [p46,p73,zero_add,add_zero] using l0 z hz 0 2 0 1
  have p74 : z ![2,2,0,2] = 0 := by
    simpa only [p20,p47,zero_add,add_zero] using l0 z hz 0 2 0 2
  have p4 : z ![0,0,1,1] = 0 := by
    simpa only [p1,p7,zero_add,add_zero] using l2 z hz 0 0 0 1
  have p22 : z ![0,2,1,1] = 0 := by
    simpa only [p19,p25,zero_add,add_zero] using l2 z hz 0 2 0 1
  have p30 : z ![1,0,1,0] = 0 := by
    simpa only [p27,p33,zero_add,add_zero] using l2 z hz 1 0 0 0
  have p31 : z ![1,0,1,1] = 0 := by
    simpa only [p28,p34,zero_add,add_zero] using l2 z hz 1 0 0 1
  have p48 : z ![1,2,1,0] = 0 := by
    simpa only [p45,p51,zero_add,add_zero] using l2 z hz 1 2 0 0
  have p49 : z ![1,2,1,1] = 0 := by
    simpa only [p46,p52,zero_add,add_zero] using l2 z hz 1 2 0 1
  have p54 : z ![2,0,0,0] = 0 := by
    simpa only [p57,p60,zero_add,add_zero] using l2 z hz 2 0 0 0
  have p72 : z ![2,2,0,0] = 0 := by
    simpa only [p75,p78,zero_add,add_zero] using l2 z hz 2 2 0 0
  have p0 : z ![0,0,0,0] = 0 := by
    simpa only [p1,p2,zero_add,add_zero] using l3 z hz 0 0 0 0
  have p3 : z ![0,0,1,0] = 0 := by
    simpa only [p4,p5,zero_add,add_zero] using l3 z hz 0 0 1 0
  have p18 : z ![0,2,0,0] = 0 := by
    simpa only [p19,p20,zero_add,add_zero] using l3 z hz 0 2 0 0
  have p21 : z ![0,2,1,0] = 0 := by
    simpa only [p22,p23,zero_add,add_zero] using l3 z hz 0 2 1 0
  have full : ∀ b c d e : T, z ![b,c,d,e] = 0 := by
    intro b c d e
    fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e
    · exact p0
    · exact p1
    · exact p2
    · exact p3
    · exact p4
    · exact p5
    · exact p6
    · exact p7
    · exact p8
    · exact p9
    · exact p10
    · exact p11
    · exact p12
    · exact p13
    · exact p14
    · exact p15
    · exact p16
    · exact p17
    · exact p18
    · exact p19
    · exact p20
    · exact p21
    · exact p22
    · exact p23
    · exact p24
    · exact p25
    · exact p26
    · exact p27
    · exact p28
    · exact p29
    · exact p30
    · exact p31
    · exact p32
    · exact p33
    · exact p34
    · exact p35
    · exact p36
    · exact p37
    · exact p38
    · exact p39
    · exact p40
    · exact p41
    · exact p42
    · exact p43
    · exact p44
    · exact p45
    · exact p46
    · exact p47
    · exact p48
    · exact p49
    · exact p50
    · exact p51
    · exact p52
    · exact p53
    · exact p54
    · exact p55
    · exact p56
    · exact p57
    · exact p58
    · exact p59
    · exact p60
    · exact p61
    · exact p62
    · exact p63
    · exact p64
    · exact p65
    · exact p66
    · exact p67
    · exact p68
    · exact p69
    · exact p70
    · exact p71
    · exact p72
    · exact p73
    · exact p74
    · exact p75
    · exact p76
    · exact p77
    · exact p78
    · exact p79
    · exact p80

  intro x
  simpa only [decomp] using full (x 0) (x 1) (x 2) (x 3)

theorem growth202 (D : ℕ → ℕ) (hD : Spec79.Reference D) (j : ℕ) :
    202 * 2^j * 8^(2^j-1 : ℕ) ≤ D (j+5) := by
  obtain ⟨a,u,v,h,hv,hm⟩ := seed202
  have cp : IsCoprime (a u) (a v) := by rw [h.2.1]; exact isCoprime_one_left
  have H := coprime_growth D hD a u v (by decide) (ofRigid h) (by rw [h.2.1]; decide)
    (by intro e; simp [e] at hv) cp j
  rw [hm,hv,show 4+j+1 = j+5 by omega] at H
  exact_mod_cast H

#print axioms a
#print axioms decomp
#print axioms zero
#print axioms sumStep
#print axioms mass
#print axioms l0
#print axioms l1
#print axioms l2
#print axioms l3
#print axioms seed202
#print axioms growth202
end SmithMarkov
