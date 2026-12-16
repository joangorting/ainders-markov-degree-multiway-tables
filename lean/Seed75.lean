import Goal75
namespace Fiber75
set_option maxHeartbeats 4000000
private def a : Tab 4 := fun x =>
  (![![![![-2,2,0],![2,2,-4],![0,-4,4]],
    ![![-1,0,1],![2,-5,3],![-1,5,-4]],
    ![![3,-2,-1],![-4,3,1],![1,-1,0]]],
    ![![![8,-2,-6],![-3,0,3],![-5,2,3]],
    ![![-5,2,3],![0,3,-3],![5,-5,0]],
    ![![-3,0,3],![3,-3,0],![0,3,-3]]],
    ![![![-6,0,6],![1,-2,1],![5,2,-7]],
    ![![6,-2,-4],![-2,2,0],![-4,0,4]],
    ![![0,2,-2],![1,0,-1],![-1,-2,3]]]] : T → T → T → T → ℤ) (x 0) (x 1) (x 2) (x 3)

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

private lemma mass : norm1 a = 200 := by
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

theorem seed : Seed := by
  refine ⟨a,![0,1,0,2],![1,0,0,0],⟨zero,by decide,?_⟩,by decide,mass⟩
  intro z hz h0 h1
  have p2 : z ![0,0,0,2] = 0 := h0 ![0,0,0,2] (by decide)
  have p6 : z ![0,0,2,0] = 0 := h0 ![0,0,2,0] (by decide)
  have p10 : z ![0,1,0,1] = 0 := h0 ![0,1,0,1] (by decide)
  have p11 : z ![0,1,0,2] = 0 := h1
  have p26 : z ![0,2,2,2] = 0 := h0 ![0,2,2,2] (by decide)
  have p31 : z ![1,0,1,1] = 0 := h0 ![1,0,1,1] (by decide)
  have p39 : z ![1,1,1,0] = 0 := h0 ![1,1,1,0] (by decide)
  have p44 : z ![1,1,2,2] = 0 := h0 ![1,1,2,2] (by decide)
  have p46 : z ![1,2,0,1] = 0 := h0 ![1,2,0,1] (by decide)
  have p50 : z ![1,2,1,2] = 0 := h0 ![1,2,1,2] (by decide)
  have p51 : z ![1,2,2,0] = 0 := h0 ![1,2,2,0] (by decide)
  have p55 : z ![2,0,0,1] = 0 := h0 ![2,0,0,1] (by decide)
  have p68 : z ![2,1,1,2] = 0 := h0 ![2,1,1,2] (by decide)
  have p70 : z ![2,1,2,1] = 0 := h0 ![2,1,2,1] (by decide)
  have p72 : z ![2,2,0,0] = 0 := h0 ![2,2,0,0] (by decide)
  have p76 : z ![2,2,1,1] = 0 := h0 ![2,2,1,1] (by decide)
  have p20 : z ![0,2,0,2] = 0 := by
    have h : z ![0,0,0,2] + z ![0,1,0,2] + z ![0,2,0,2] = 0 := l1 z hz 0 0 0 2
    simpa only [p2,p11,zero_add,add_zero] using h
  have p23 : z ![0,2,1,2] = 0 := by
    have h : z ![0,2,0,2] + z ![0,2,1,2] + z ![0,2,2,2] = 0 := l2 z hz 0 2 0 2
    simpa only [p20,p26,zero_add,add_zero] using h
  have p9 : z ![0,1,0,0] = 0 := by
    have h : z ![0,1,0,0] + z ![0,1,0,1] + z ![0,1,0,2] = 0 := l3 z hz 0 1 0 0
    simpa only [p10,p11,zero_add,add_zero] using h
  have p77 : z ![2,2,1,2] = 0 := by
    have h : z ![0,2,1,2] + z ![1,2,1,2] + z ![2,2,1,2] = 0 := l0 z hz 0 2 1 2
    simpa only [p23,p50,zero_add,add_zero] using h
  have p59 : z ![2,0,1,2] = 0 := by
    have h : z ![2,0,1,2] + z ![2,1,1,2] + z ![2,2,1,2] = 0 := l1 z hz 2 0 1 2
    simpa only [p68,p77,zero_add,add_zero] using h
  have p75 : z ![2,2,1,0] = 0 := by
    have h : z ![2,2,1,0] + z ![2,2,1,1] + z ![2,2,1,2] = 0 := l3 z hz 2 2 1 0
    simpa only [p76,p77,zero_add,add_zero] using h
  have p78 : z ![2,2,2,0] = 0 := by
    have h : z ![2,2,0,0] + z ![2,2,1,0] + z ![2,2,2,0] = 0 := l2 z hz 2 2 0 0
    simpa only [p72,p75,zero_add,add_zero] using h
  have p24 : z ![0,2,2,0] = 0 := by
    have h : z ![0,2,2,0] + z ![1,2,2,0] + z ![2,2,2,0] = 0 := l0 z hz 0 2 2 0
    simpa only [p51,p78,zero_add,add_zero] using h
  have p15 : z ![0,1,2,0] = 0 := by
    have h : z ![0,0,2,0] + z ![0,1,2,0] + z ![0,2,2,0] = 0 := l1 z hz 0 0 2 0
    simpa only [p6,p24,zero_add,add_zero] using h
  have p12 : z ![0,1,1,0] = 0 := by
    have h : z ![0,1,0,0] + z ![0,1,1,0] + z ![0,1,2,0] = 0 := l2 z hz 0 1 0 0
    simpa only [p9,p15,zero_add,add_zero] using h
  have p25 : z ![0,2,2,1] = 0 := by
    have h : z ![0,2,2,0] + z ![0,2,2,1] + z ![0,2,2,2] = 0 := l3 z hz 0 2 2 0
    simpa only [p24,p26,zero_add,add_zero] using h
  have p66 : z ![2,1,1,0] = 0 := by
    have h : z ![0,1,1,0] + z ![1,1,1,0] + z ![2,1,1,0] = 0 := l0 z hz 0 1 1 0
    simpa only [p12,p39,zero_add,add_zero] using h
  have p57 : z ![2,0,1,0] = 0 := by
    have h : z ![2,0,1,0] + z ![2,1,1,0] + z ![2,2,1,0] = 0 := l1 z hz 2 0 1 0
    simpa only [p66,p75,zero_add,add_zero] using h
  have p58 : z ![2,0,1,1] = 0 := by
    have h : z ![2,0,1,0] + z ![2,0,1,1] + z ![2,0,1,2] = 0 := l3 z hz 2 0 1 0
    simpa only [p57,p59,zero_add,add_zero] using h
  have p67 : z ![2,1,1,1] = 0 := by
    have h : z ![2,1,1,0] + z ![2,1,1,1] + z ![2,1,1,2] = 0 := l3 z hz 2 1 1 0
    simpa only [p66,p68,zero_add,add_zero] using h
  have p4 : z ![0,0,1,1] = 0 := by
    have h : z ![0,0,1,1] + z ![1,0,1,1] + z ![2,0,1,1] = 0 := l0 z hz 0 0 1 1
    simpa only [p31,p58,zero_add,add_zero] using h
  have p61 : z ![2,0,2,1] = 0 := by
    have h : z ![2,0,0,1] + z ![2,0,1,1] + z ![2,0,2,1] = 0 := l2 z hz 2 0 0 1
    simpa only [p55,p58,zero_add,add_zero] using h
  have p64 : z ![2,1,0,1] = 0 := by
    have h : z ![2,1,0,1] + z ![2,1,1,1] + z ![2,1,2,1] = 0 := l2 z hz 2 1 0 1
    simpa only [p67,p70,zero_add,add_zero] using h
  have p37 : z ![1,1,0,1] = 0 := by
    have h : z ![0,1,0,1] + z ![1,1,0,1] + z ![2,1,0,1] = 0 := l0 z hz 0 1 0 1
    simpa only [p10,p64,zero_add,add_zero] using h
  have p28 : z ![1,0,0,1] = 0 := by
    have h : z ![1,0,0,1] + z ![1,1,0,1] + z ![1,2,0,1] = 0 := l1 z hz 1 0 0 1
    simpa only [p37,p46,zero_add,add_zero] using h
  have p73 : z ![2,2,0,1] = 0 := by
    have h : z ![2,0,0,1] + z ![2,1,0,1] + z ![2,2,0,1] = 0 := l1 z hz 2 0 0 1
    simpa only [p55,p64,zero_add,add_zero] using h
  have p79 : z ![2,2,2,1] = 0 := by
    have h : z ![2,0,2,1] + z ![2,1,2,1] + z ![2,2,2,1] = 0 := l1 z hz 2 0 2 1
    simpa only [p61,p70,zero_add,add_zero] using h
  have p34 : z ![1,0,2,1] = 0 := by
    have h : z ![1,0,0,1] + z ![1,0,1,1] + z ![1,0,2,1] = 0 := l2 z hz 1 0 0 1
    simpa only [p28,p31,zero_add,add_zero] using h
  have p74 : z ![2,2,0,2] = 0 := by
    have h : z ![2,2,0,0] + z ![2,2,0,1] + z ![2,2,0,2] = 0 := l3 z hz 2 2 0 0
    simpa only [p72,p73,zero_add,add_zero] using h
  have p80 : z ![2,2,2,2] = 0 := by
    have h : z ![2,2,2,0] + z ![2,2,2,1] + z ![2,2,2,2] = 0 := l3 z hz 2 2 2 0
    simpa only [p78,p79,zero_add,add_zero] using h
  have p1 : z ![0,0,0,1] = 0 := by
    have h : z ![0,0,0,1] + z ![1,0,0,1] + z ![2,0,0,1] = 0 := l0 z hz 0 0 0 1
    simpa only [p28,p55,zero_add,add_zero] using h
  have p7 : z ![0,0,2,1] = 0 := by
    have h : z ![0,0,2,1] + z ![1,0,2,1] + z ![2,0,2,1] = 0 := l0 z hz 0 0 2 1
    simpa only [p34,p61,zero_add,add_zero] using h
  have p19 : z ![0,2,0,1] = 0 := by
    have h : z ![0,2,0,1] + z ![1,2,0,1] + z ![2,2,0,1] = 0 := l0 z hz 0 2 0 1
    simpa only [p46,p73,zero_add,add_zero] using h
  have p47 : z ![1,2,0,2] = 0 := by
    have h : z ![0,2,0,2] + z ![1,2,0,2] + z ![2,2,0,2] = 0 := l0 z hz 0 2 0 2
    simpa only [p20,p74,zero_add,add_zero] using h
  have p52 : z ![1,2,2,1] = 0 := by
    have h : z ![0,2,2,1] + z ![1,2,2,1] + z ![2,2,2,1] = 0 := l0 z hz 0 2 2 1
    simpa only [p25,p79,zero_add,add_zero] using h
  have p53 : z ![1,2,2,2] = 0 := by
    have h : z ![0,2,2,2] + z ![1,2,2,2] + z ![2,2,2,2] = 0 := l0 z hz 0 2 2 2
    simpa only [p26,p80,zero_add,add_zero] using h
  have p16 : z ![0,1,2,1] = 0 := by
    have h : z ![0,0,2,1] + z ![0,1,2,1] + z ![0,2,2,1] = 0 := l1 z hz 0 0 2 1
    simpa only [p7,p25,zero_add,add_zero] using h
  have p43 : z ![1,1,2,1] = 0 := by
    have h : z ![1,0,2,1] + z ![1,1,2,1] + z ![1,2,2,1] = 0 := l1 z hz 1 0 2 1
    simpa only [p34,p52,zero_add,add_zero] using h
  have p35 : z ![1,0,2,2] = 0 := by
    have h : z ![1,0,2,2] + z ![1,1,2,2] + z ![1,2,2,2] = 0 := l1 z hz 1 0 2 2
    simpa only [p44,p53,zero_add,add_zero] using h
  have p13 : z ![0,1,1,1] = 0 := by
    have h : z ![0,1,0,1] + z ![0,1,1,1] + z ![0,1,2,1] = 0 := l2 z hz 0 1 0 1
    simpa only [p10,p16,zero_add,add_zero] using h
  have p22 : z ![0,2,1,1] = 0 := by
    have h : z ![0,2,0,1] + z ![0,2,1,1] + z ![0,2,2,1] = 0 := l2 z hz 0 2 0 1
    simpa only [p19,p25,zero_add,add_zero] using h
  have p40 : z ![1,1,1,1] = 0 := by
    have h : z ![1,1,0,1] + z ![1,1,1,1] + z ![1,1,2,1] = 0 := l2 z hz 1 1 0 1
    simpa only [p37,p43,zero_add,add_zero] using h
  have p49 : z ![1,2,1,1] = 0 := by
    have h : z ![1,2,0,1] + z ![1,2,1,1] + z ![1,2,2,1] = 0 := l2 z hz 1 2 0 1
    simpa only [p46,p52,zero_add,add_zero] using h
  have p0 : z ![0,0,0,0] = 0 := by
    have h : z ![0,0,0,0] + z ![0,0,0,1] + z ![0,0,0,2] = 0 := l3 z hz 0 0 0 0
    simpa only [p1,p2,zero_add,add_zero] using h
  have p8 : z ![0,0,2,2] = 0 := by
    have h : z ![0,0,2,0] + z ![0,0,2,1] + z ![0,0,2,2] = 0 := l3 z hz 0 0 2 0
    simpa only [p6,p7,zero_add,add_zero] using h
  have p14 : z ![0,1,1,2] = 0 := by
    have h : z ![0,1,1,0] + z ![0,1,1,1] + z ![0,1,1,2] = 0 := l3 z hz 0 1 1 0
    simpa only [p12,p13,zero_add,add_zero] using h
  have p17 : z ![0,1,2,2] = 0 := by
    have h : z ![0,1,2,0] + z ![0,1,2,1] + z ![0,1,2,2] = 0 := l3 z hz 0 1 2 0
    simpa only [p15,p16,zero_add,add_zero] using h
  have p18 : z ![0,2,0,0] = 0 := by
    have h : z ![0,2,0,0] + z ![0,2,0,1] + z ![0,2,0,2] = 0 := l3 z hz 0 2 0 0
    simpa only [p19,p20,zero_add,add_zero] using h
  have p21 : z ![0,2,1,0] = 0 := by
    have h : z ![0,2,1,0] + z ![0,2,1,1] + z ![0,2,1,2] = 0 := l3 z hz 0 2 1 0
    simpa only [p22,p23,zero_add,add_zero] using h
  have p33 : z ![1,0,2,0] = 0 := by
    have h : z ![1,0,2,0] + z ![1,0,2,1] + z ![1,0,2,2] = 0 := l3 z hz 1 0 2 0
    simpa only [p34,p35,zero_add,add_zero] using h
  have p41 : z ![1,1,1,2] = 0 := by
    have h : z ![1,1,1,0] + z ![1,1,1,1] + z ![1,1,1,2] = 0 := l3 z hz 1 1 1 0
    simpa only [p39,p40,zero_add,add_zero] using h
  have p42 : z ![1,1,2,0] = 0 := by
    have h : z ![1,1,2,0] + z ![1,1,2,1] + z ![1,1,2,2] = 0 := l3 z hz 1 1 2 0
    simpa only [p43,p44,zero_add,add_zero] using h
  have p45 : z ![1,2,0,0] = 0 := by
    have h : z ![1,2,0,0] + z ![1,2,0,1] + z ![1,2,0,2] = 0 := l3 z hz 1 2 0 0
    simpa only [p46,p47,zero_add,add_zero] using h
  have p48 : z ![1,2,1,0] = 0 := by
    have h : z ![1,2,1,0] + z ![1,2,1,1] + z ![1,2,1,2] = 0 := l3 z hz 1 2 1 0
    simpa only [p49,p50,zero_add,add_zero] using h
  have p60 : z ![2,0,2,0] = 0 := by
    have h : z ![0,0,2,0] + z ![1,0,2,0] + z ![2,0,2,0] = 0 := l0 z hz 0 0 2 0
    simpa only [p6,p33,zero_add,add_zero] using h
  have p62 : z ![2,0,2,2] = 0 := by
    have h : z ![0,0,2,2] + z ![1,0,2,2] + z ![2,0,2,2] = 0 := l0 z hz 0 0 2 2
    simpa only [p8,p35,zero_add,add_zero] using h
  have p69 : z ![2,1,2,0] = 0 := by
    have h : z ![0,1,2,0] + z ![1,1,2,0] + z ![2,1,2,0] = 0 := l0 z hz 0 1 2 0
    simpa only [p15,p42,zero_add,add_zero] using h
  have p71 : z ![2,1,2,2] = 0 := by
    have h : z ![0,1,2,2] + z ![1,1,2,2] + z ![2,1,2,2] = 0 := l0 z hz 0 1 2 2
    simpa only [p17,p44,zero_add,add_zero] using h
  have p3 : z ![0,0,1,0] = 0 := by
    have h : z ![0,0,1,0] + z ![0,1,1,0] + z ![0,2,1,0] = 0 := l1 z hz 0 0 1 0
    simpa only [p12,p21,zero_add,add_zero] using h
  have p5 : z ![0,0,1,2] = 0 := by
    have h : z ![0,0,1,2] + z ![0,1,1,2] + z ![0,2,1,2] = 0 := l1 z hz 0 0 1 2
    simpa only [p14,p23,zero_add,add_zero] using h
  have p30 : z ![1,0,1,0] = 0 := by
    have h : z ![1,0,1,0] + z ![1,1,1,0] + z ![1,2,1,0] = 0 := l1 z hz 1 0 1 0
    simpa only [p39,p48,zero_add,add_zero] using h
  have p32 : z ![1,0,1,2] = 0 := by
    have h : z ![1,0,1,2] + z ![1,1,1,2] + z ![1,2,1,2] = 0 := l1 z hz 1 0 1 2
    simpa only [p41,p50,zero_add,add_zero] using h
  have p27 : z ![1,0,0,0] = 0 := by
    have h : z ![1,0,0,0] + z ![1,0,1,0] + z ![1,0,2,0] = 0 := l2 z hz 1 0 0 0
    simpa only [p30,p33,zero_add,add_zero] using h
  have p29 : z ![1,0,0,2] = 0 := by
    have h : z ![1,0,0,2] + z ![1,0,1,2] + z ![1,0,2,2] = 0 := l2 z hz 1 0 0 2
    simpa only [p32,p35,zero_add,add_zero] using h
  have p36 : z ![1,1,0,0] = 0 := by
    have h : z ![1,1,0,0] + z ![1,1,1,0] + z ![1,1,2,0] = 0 := l2 z hz 1 1 0 0
    simpa only [p39,p42,zero_add,add_zero] using h
  have p38 : z ![1,1,0,2] = 0 := by
    have h : z ![1,1,0,2] + z ![1,1,1,2] + z ![1,1,2,2] = 0 := l2 z hz 1 1 0 2
    simpa only [p41,p44,zero_add,add_zero] using h
  have p54 : z ![2,0,0,0] = 0 := by
    have h : z ![2,0,0,0] + z ![2,0,1,0] + z ![2,0,2,0] = 0 := l2 z hz 2 0 0 0
    simpa only [p57,p60,zero_add,add_zero] using h
  have p56 : z ![2,0,0,2] = 0 := by
    have h : z ![2,0,0,2] + z ![2,0,1,2] + z ![2,0,2,2] = 0 := l2 z hz 2 0 0 2
    simpa only [p59,p62,zero_add,add_zero] using h
  have p63 : z ![2,1,0,0] = 0 := by
    have h : z ![2,1,0,0] + z ![2,1,1,0] + z ![2,1,2,0] = 0 := l2 z hz 2 1 0 0
    simpa only [p66,p69,zero_add,add_zero] using h
  have p65 : z ![2,1,0,2] = 0 := by
    have h : z ![2,1,0,2] + z ![2,1,1,2] + z ![2,1,2,2] = 0 := l2 z hz 2 1 0 2
    simpa only [p68,p71,zero_add,add_zero] using h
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

#print axioms decomp
#print axioms zero
#print axioms sumStep
#print axioms mass
#print axioms l0
#print axioms l1
#print axioms l2
#print axioms l3
#print axioms seed
/- Vendored from Paper 6, FiberCert v1.0.0-rc3 (MIT, see FIBERCERT_LICENSE). -/
#print axioms a

end Fiber75
