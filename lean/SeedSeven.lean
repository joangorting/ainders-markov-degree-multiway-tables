import GammaDenseSeed
/- Seven-bit gain 4,251,286 with first two bits fixed to zero as a protected face.
   Digits are ordered lexicographically, last digit fastest. Companion numerical certificate in check_seed7.py.
   The proof extracts signed subcube equations via successive restrictions and differences,
   then eliminates 128 variables using explicit sparse rational linear combinations. -/
noncomputable section
namespace Gamma.Dense.Seven
open Fiber75 Finset
set_option maxHeartbeats 40000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
abbrev X := Bit × Bit × Bit × Bit × Bit × Bit × Bit
def v : X → ℚ := fun ⟨a0,a1,a2,a3,a4,a5,a6⟩ =>
  (if a0 = 0 then (if a1 = 0 then (if a2 = 0 then (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 1 else 4251286) else (if a6 = 0 then 0 else 0)) else (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0)) else (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0)))) else (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0)) else (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0)) else (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then 0 else 0))))) else (if a2 = 0 then (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 4) else (if a6 = 0 then 76 else -17158)) else (if a5 = 0 then (if a6 = 0 then 119244 else 119235) else (if a6 = 0 then 155 else 694))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then -119257 else -119266) else (if a6 = 0 then -33065 else -31568)) else (if a5 = 0 then (if a6 = 0 then 9 else 0) else (if a6 = 0 then -130099 else -128602)))) else (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then -76 else -72) else (if a6 = 0 then 0 else 100075)) else (if a5 = 0 then (if a6 = 0 then 0 else 1121) else (if a6 = 0 then -274 else -111))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 4) else (if a6 = 0 then -33141 else -1605445)) else (if a5 = 0 then (if a6 = 0 then -265 else 1232) else (if a6 = 0 then -1497 else 0)))))) else (if a1 = 0 then (if a2 = 0 then (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 8 else 1351861) else (if a6 = 0 then 8 else -669024)) else (if a5 = 0 then (if a6 = 0 then 7 else 7) else (if a6 = 0 then 11 else -798))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 12 else 21) else (if a6 = 0 then 993512 else 993512)) else (if a5 = 0 then (if a6 = 0 then 0 else -1152270) else (if a6 = 0 then 8555 else -9131)))) else (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then -4 else 72) else (if a6 = 0 then 0 else -550181)) else (if a5 = 0 then (if a6 = 0 then -1 else 7) else (if a6 = 0 then 3 else 7))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 21) else (if a6 = 0 then 632684 else 33452)) else (if a5 = 0 then (if a6 = 0 then -9 else -9) else (if a6 = 0 then -152746 else -1087229))))) else (if a2 = 0 then (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 10 else 49074) else (if a6 = 0 then 87 else 0)) else (if a5 = 0 then (if a6 = 0 then 9 else 971) else (if a6 = 0 then 166 else 166))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 0 else 0) else (if a6 = 0 then -104796 else -93939)) else (if a5 = 0 then (if a6 = 0 then 9 else 151460) else (if a6 = 0 then -2302 else -9131)))) else (if a3 = 0 then (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then -76 else 0) else (if a6 = 0 then -76 else 68158)) else (if a5 = 0 then (if a6 = 0 then 32262 else 33387) else (if a6 = 0 then 3 else 166))) else (if a4 = 0 then (if a5 = 0 then (if a6 = 0 then 15544 else -33431) else (if a6 = 0 then -19183 else 0)) else (if a5 = 0 then (if a6 = 0 then 0 else -9) else (if a6 = 0 then -34727 else -33230)))))))
private theorem dif {Y : Type} [Box Y] [Fintype Y] {v w : Bit × Y → ℚ} (h : Keeps v w) :
    Keeps (fun y => v (0,y)-v (1,y)) (fun y => w (0,y)-w (1,y)) := by
  intro r hr hr0
  have hs : Row sign := ⟨fun _ => sign,fun _ => by norm_num [Valid,sign],fun _ => by erw [Fintype.prod_unique (ι := Unit)]; rfl⟩
  simp only [mul_sub, sum_sub_distrib] at hr0 ⊢
  simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, sign, ite_true, ite_false, ↓reduceIte,
      zero_ne_one, one_ne_zero, one_mul, neg_one_mul, neg_mul, sum_neg_distrib, sub_eq_add_neg]
    using h _ (hs.pair hr) (by
      simpa only [Fintype.sum_prod_type, Fin.sum_univ_two, sign, ite_true, ite_false, ↓reduceIte,
        zero_ne_one, one_ne_zero, one_mul, neg_one_mul, neg_mul, sum_neg_distrib, sub_eq_add_neg] using hr0)

private theorem eqb {u w : Bit → ℚ} (h : Keeps u w) (e : u 0 - u 1 = 0) : w 0 - w 1 = 0 :=
  sub_eq_zero.mpr (bitEdge _ _ _ _ h (sub_eq_zero.mp e))

private theorem vanish (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 : ℚ)
  (h0 : x0 = 0)
  (h1 : x2 = 0)
  (h2 : (x2 - x3) = 0)
  (h3 : x4 = 0)
  (h4 : (x4 - x5) = 0)
  (h5 : x6 = 0)
  (h6 : (x6 - x7) = 0)
  (h7 : x8 = 0)
  (h8 : (x8 - x9) = 0)
  (h9 : x10 = 0)
  (h10 : (x10 - x11) = 0)
  (h11 : x12 = 0)
  (h12 : (x12 - x13) = 0)
  (h13 : x14 = 0)
  (h14 : (x14 - x15) = 0)
  (h15 : x16 = 0)
  (h16 : (x16 - x17) = 0)
  (h17 : x18 = 0)
  (h18 : (x18 - x19) = 0)
  (h19 : x20 = 0)
  (h20 : (x20 - x21) = 0)
  (h21 : x22 = 0)
  (h22 : (x22 - x23) = 0)
  (h23 : x24 = 0)
  (h24 : (x24 - x25) = 0)
  (h25 : x26 = 0)
  (h26 : (x26 - x27) = 0)
  (h27 : x28 = 0)
  (h28 : (x28 - x29) = 0)
  (h29 : x30 = 0)
  (h30 : (x30 - x31) = 0)
  (h31 : ((((((x8 - x72) - (x40 - x104)) - ((x24 - x88) - (x56 - x120))) - (((x12 - x76) - (x44 - x108)) - ((x28 - x92) - (x60 - x124)))) - ((((x10 - x74) - (x42 - x106)) - ((x26 - x90) - (x58 - x122))) - (((x14 - x78) - (x46 - x110)) - ((x30 - x94) - (x62 - x126))))) - (((((x9 - x73) - (x41 - x105)) - ((x25 - x89) - (x57 - x121))) - (((x13 - x77) - (x45 - x109)) - ((x29 - x93) - (x61 - x125)))) - ((((x11 - x75) - (x43 - x107)) - ((x27 - x91) - (x59 - x123))) - (((x15 - x79) - (x47 - x111)) - ((x31 - x95) - (x63 - x127)))))) = 0)
  (h32 : x32 = 0)
  (h33 : ((((x0 - x64) - (x16 - x80)) - ((x8 - x72) - (x24 - x88))) - (((x4 - x68) - (x20 - x84)) - ((x12 - x76) - (x28 - x92)))) = 0)
  (h34 : (((x21 - x53) - (x29 - x61)) - ((x23 - x55) - (x31 - x63))) = 0)
  (h35 : (((x49 - x113) - (x53 - x117)) - ((x51 - x115) - (x55 - x119))) = 0)
  (h36 : (((x33 - x49) - (x37 - x53)) - ((x35 - x51) - (x39 - x55))) = 0)
  (h37 : ((x40 - x44) - (x41 - x45)) = 0)
  (h38 : ((x6 - x70) - (x38 - x102)) = 0)
  (h39 : ((((x36 - x52) - (x44 - x60)) - ((x38 - x54) - (x46 - x62))) - (((x37 - x53) - (x45 - x61)) - ((x39 - x55) - (x47 - x63)))) = 0)
  (h40 : ((((x0 - x64) - (x32 - x96)) - ((x8 - x72) - (x40 - x104))) - (((x4 - x68) - (x36 - x100)) - ((x12 - x76) - (x44 - x108)))) = 0)
  (h41 : ((x36 - x44) - (x37 - x45)) = 0)
  (h42 : ((x120 - x124) - (x122 - x126)) = 0)
  (h43 : (((x28 - x60) - (x30 - x62)) - ((x29 - x61) - (x31 - x63))) = 0)
  (h44 : (x44 - x108) = 0)
  (h45 : (x13 - x45) = 0)
  (h46 : (((x41 - x105) - (x57 - x121)) - ((x45 - x109) - (x61 - x125))) = 0)
  (h47 : ((x42 - x46) - (x43 - x47)) = 0)
  (h48 : ((x17 - x81) - (x49 - x113)) = 0)
  (h49 : ((x32 - x48) - (x33 - x49)) = 0)
  (h50 : x50 = 0)
  (h51 : ((((x32 - x96) - (x48 - x112)) - ((x34 - x98) - (x50 - x114))) - (((x33 - x97) - (x49 - x113)) - ((x35 - x99) - (x51 - x115)))) = 0)
  (h52 : (x20 - x52) = 0)
  (h53 : ((x54 - x118) - (x55 - x119)) = 0)
  (h54 : (((x33 - x49) - (x41 - x57)) - ((x37 - x53) - (x45 - x61))) = 0)
  (h55 : ((((x20 - x84) - (x52 - x116)) - ((x22 - x86) - (x54 - x118))) - (((x21 - x85) - (x53 - x117)) - ((x23 - x87) - (x55 - x119)))) = 0)
  (h56 : x56 = 0)
  (h57 : (((x16 - x48) - (x24 - x56)) - ((x17 - x49) - (x25 - x57))) = 0)
  (h58 : ((x34 - x50) - (x42 - x58)) = 0)
  (h59 : (((((x1 - x65) - (x33 - x97)) - ((x17 - x81) - (x49 - x113))) - (((x9 - x73) - (x41 - x105)) - ((x25 - x89) - (x57 - x121)))) - ((((x3 - x67) - (x35 - x99)) - ((x19 - x83) - (x51 - x115))) - (((x11 - x75) - (x43 - x107)) - ((x27 - x91) - (x59 - x123))))) = 0)
  (h60 : ((((x12 - x76) - (x44 - x108)) - ((x28 - x92) - (x60 - x124))) - (((x14 - x78) - (x46 - x110)) - ((x30 - x94) - (x62 - x126)))) = 0)
  (h61 : ((((x33 - x97) - (x41 - x105)) - ((x37 - x101) - (x45 - x109))) - (((x35 - x99) - (x43 - x107)) - ((x39 - x103) - (x47 - x111)))) = 0)
  (h62 : x63 = 0)
  (h63 : ((x46 - x62) - (x47 - x63)) = 0)
  (h64 : (x18 - x82) = 0)
  (h65 : (((x65 - x97) - (x73 - x105)) - ((x69 - x101) - (x77 - x109))) = 0)
  (h66 : (x64 - x66) = 0)
  (h67 : (((x75 - x107) - (x91 - x123)) - ((x79 - x111) - (x95 - x127))) = 0)
  (h68 : (x85 - x87) = 0)
  (h69 : ((x5 - x69) - (x21 - x85)) = 0)
  (h70 : ((x34 - x98) - (x38 - x102)) = 0)
  (h71 : (((x7 - x71) - (x39 - x103)) - ((x23 - x87) - (x55 - x119))) = 0)
  (h72 : ((x80 - x84) - (x82 - x86)) = 0)
  (h73 : x105 = 0)
  (h74 : (((x67 - x83) - (x75 - x91)) - ((x71 - x87) - (x79 - x95))) = 0)
  (h75 : ((x10 - x74) - (x11 - x75)) = 0)
  (h76 : x76 = 0)
  (h77 : ((((x9 - x73) - (x41 - x105)) - ((x13 - x77) - (x45 - x109))) - (((x11 - x75) - (x43 - x107)) - ((x15 - x79) - (x47 - x111)))) = 0)
  (h78 : (x79 - x111) = 0)
  (h79 : ((((x10 - x74) - (x42 - x106)) - ((x14 - x78) - (x46 - x110))) - (((x11 - x75) - (x43 - x107)) - ((x15 - x79) - (x47 - x111)))) = 0)
  (h80 : ((((x65 - x97) - (x81 - x113)) - ((x73 - x105) - (x89 - x121))) - (((x69 - x101) - (x85 - x117)) - ((x77 - x109) - (x93 - x125)))) = 0)
  (h81 : ((x80 - x112) - (x81 - x113)) = 0)
  (h82 : (((x2 - x66) - (x18 - x82)) - ((x6 - x70) - (x22 - x86))) = 0)
  (h83 : ((((x19 - x83) - (x51 - x115)) - ((x27 - x91) - (x59 - x123))) - (((x23 - x87) - (x55 - x119)) - ((x31 - x95) - (x63 - x127)))) = 0)
  (h84 : ((x0 - x64) - (x4 - x68)) = 0)
  (h85 : ((((x16 - x80) - (x48 - x112)) - ((x20 - x84) - (x52 - x116))) - (((x17 - x81) - (x49 - x113)) - ((x21 - x85) - (x53 - x117)))) = 0)
  (h86 : (x68 - x69) = 0)
  (h87 : ((x68 - x84) - (x70 - x86)) = 0)
  (h88 : (x24 - x88) = 0)
  (h89 : (x73 - x89) = 0)
  (h90 : ((x89 - x121) - (x91 - x123)) = 0)
  (h91 : (((x82 - x114) - (x90 - x122)) - ((x83 - x115) - (x91 - x123))) = 0)
  (h92 : ((x64 - x80) - (x72 - x88)) = 0)
  (h93 : ((x28 - x92) - (x29 - x93)) = 0)
  (h94 : ((((x6 - x70) - (x38 - x102)) - ((x22 - x86) - (x54 - x118))) - (((x14 - x78) - (x46 - x110)) - ((x30 - x94) - (x62 - x126)))) = 0)
  (h95 : (((((x64 - x80) - (x72 - x88)) - ((x68 - x84) - (x76 - x92))) - (((x66 - x82) - (x74 - x90)) - ((x70 - x86) - (x78 - x94)))) - ((((x65 - x81) - (x73 - x89)) - ((x69 - x85) - (x77 - x93))) - (((x67 - x83) - (x75 - x91)) - ((x71 - x87) - (x79 - x95))))) = 0)
  (h96 : (x100 - x108) = 0)
  (h97 : ((((x32 - x96) - (x48 - x112)) - ((x40 - x104) - (x56 - x120))) - (((x33 - x97) - (x49 - x113)) - ((x41 - x105) - (x57 - x121)))) = 0)
  (h98 : ((x32 - x48) - (x34 - x50)) = 0)
  (h99 : x99 = 0)
  (h100 : ((x64 - x96) - (x68 - x100)) = 0)
  (h101 : ((x69 - x101) - (x71 - x103)) = 0)
  (h102 : (((x66 - x98) - (x82 - x114)) - ((x70 - x102) - (x86 - x118))) = 0)
  (h103 : (x102 - x103) = 0)
  (h104 : x104 = 0)
  (h105 : (((x8 - x72) - (x40 - x104)) - ((x9 - x73) - (x41 - x105))) = 0)
  (h106 : (((x105 - x121) - (x109 - x125)) - ((x107 - x123) - (x111 - x127))) = 0)
  (h107 : ((((x34 - x98) - (x42 - x106)) - ((x38 - x102) - (x46 - x110))) - (((x35 - x99) - (x43 - x107)) - ((x39 - x103) - (x47 - x111)))) = 0)
  (h108 : ((x76 - x108) - (x92 - x124)) = 0)
  (h109 : ((((x4 - x68) - (x36 - x100)) - ((x12 - x76) - (x44 - x108))) - (((x6 - x70) - (x38 - x102)) - ((x14 - x78) - (x46 - x110)))) = 0)
  (h110 : (((x100 - x116) - (x108 - x124)) - ((x102 - x118) - (x110 - x126))) = 0)
  (h111 : (((x53 - x117) - (x61 - x125)) - ((x55 - x119) - (x63 - x127))) = 0)
  (h112 : x113 = 0)
  (h113 : (x48 - x112) = 0)
  (h114 : (x112 - x114) = 0)
  (h115 : (((x112 - x120) - (x114 - x122)) - ((x113 - x121) - (x115 - x123))) = 0)
  (h116 : (((x49 - x113) - (x57 - x121)) - ((x53 - x117) - (x61 - x125))) = 0)
  (h117 : (((x100 - x116) - (x102 - x118)) - ((x101 - x117) - (x103 - x119))) = 0)
  (h118 : (x86 - x118) = 0)
  (h119 : (x103 - x119) = 0)
  (h120 : (((x45 - x109) - (x61 - x125)) - ((x47 - x111) - (x63 - x127))) = 0)
  (h121 : (((x0 - x64) - (x32 - x96)) - ((x2 - x66) - (x34 - x98))) = 0)
  (h122 : x123 = 0)
  (h123 : (((x106 - x122) - (x110 - x126)) - ((x107 - x123) - (x111 - x127))) = 0)
  (h124 : x124 = 0)
  (h125 : (x93 - x125) = 0)
  (h126 : ((((x48 - x112) - (x56 - x120)) - ((x52 - x116) - (x60 - x124))) - (((x50 - x114) - (x58 - x122)) - ((x54 - x118) - (x62 - x126)))) = 0)
  (h127 : (((x54 - x118) - (x62 - x126)) - ((x55 - x119) - (x63 - x127))) = 0)
    : x0 = 0 ∧ x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 ∧ x9 = 0 ∧ x10 = 0 ∧ x11 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x14 = 0 ∧ x15 = 0 ∧ x16 = 0 ∧ x17 = 0 ∧ x18 = 0 ∧ x19 = 0 ∧ x20 = 0 ∧ x21 = 0 ∧ x22 = 0 ∧ x23 = 0 ∧ x24 = 0 ∧ x25 = 0 ∧ x26 = 0 ∧ x27 = 0 ∧ x28 = 0 ∧ x29 = 0 ∧ x30 = 0 ∧ x31 = 0 ∧ x32 = 0 ∧ x33 = 0 ∧ x34 = 0 ∧ x35 = 0 ∧ x36 = 0 ∧ x37 = 0 ∧ x38 = 0 ∧ x39 = 0 ∧ x40 = 0 ∧ x41 = 0 ∧ x42 = 0 ∧ x43 = 0 ∧ x44 = 0 ∧ x45 = 0 ∧ x46 = 0 ∧ x47 = 0 ∧ x48 = 0 ∧ x49 = 0 ∧ x50 = 0 ∧ x51 = 0 ∧ x52 = 0 ∧ x53 = 0 ∧ x54 = 0 ∧ x55 = 0 ∧ x56 = 0 ∧ x57 = 0 ∧ x58 = 0 ∧ x59 = 0 ∧ x60 = 0 ∧ x61 = 0 ∧ x62 = 0 ∧ x63 = 0 ∧ x64 = 0 ∧ x65 = 0 ∧ x66 = 0 ∧ x67 = 0 ∧ x68 = 0 ∧ x69 = 0 ∧ x70 = 0 ∧ x71 = 0 ∧ x72 = 0 ∧ x73 = 0 ∧ x74 = 0 ∧ x75 = 0 ∧ x76 = 0 ∧ x77 = 0 ∧ x78 = 0 ∧ x79 = 0 ∧ x80 = 0 ∧ x81 = 0 ∧ x82 = 0 ∧ x83 = 0 ∧ x84 = 0 ∧ x85 = 0 ∧ x86 = 0 ∧ x87 = 0 ∧ x88 = 0 ∧ x89 = 0 ∧ x90 = 0 ∧ x91 = 0 ∧ x92 = 0 ∧ x93 = 0 ∧ x94 = 0 ∧ x95 = 0 ∧ x96 = 0 ∧ x97 = 0 ∧ x98 = 0 ∧ x99 = 0 ∧ x100 = 0 ∧ x101 = 0 ∧ x102 = 0 ∧ x103 = 0 ∧ x104 = 0 ∧ x105 = 0 ∧ x106 = 0 ∧ x107 = 0 ∧ x108 = 0 ∧ x109 = 0 ∧ x110 = 0 ∧ x111 = 0 ∧ x112 = 0 ∧ x113 = 0 ∧ x114 = 0 ∧ x115 = 0 ∧ x116 = 0 ∧ x117 = 0 ∧ x118 = 0 ∧ x119 = 0 ∧ x120 = 0 ∧ x121 = 0 ∧ x122 = 0 ∧ x123 = 0 ∧ x124 = 0 ∧ x125 = 0 ∧ x126 = 0 ∧ x127 = 0 := by
  have e0 : (-1) * x27 = 0 := by linear_combination h26 + (-1) * h25
  have e1 : x8 + (-1) * x9 + (-1) * x10 + x11 + (-1) * x12 + x13 + x14 + (-1) * x15 + (-1) * x24 + x25 + (-1) * x27 + x28 + (-1) * x29 + (-1) * x30 + x31 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + x56 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + x88 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + x104 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination h31 + (-1) * h25
  have e2 : (-1) * x3 = 0 := by linear_combination h2 + (-1) * h1
  have e3 : (-1) * x6 + (-1) * x18 + x22 + (-1) * x66 + x70 + x82 + (-1) * x86 = 0 := by linear_combination h82 + (-1) * h1
  have e4 : x0 + (-1) * x32 + x34 + (-1) * x64 + x66 + x96 + (-1) * x98 = 0 := by linear_combination h121 + h1
  have e5 : (-1) * x1 + x9 + (-1) * x11 + x17 + (-1) * x19 + (-1) * x25 + x27 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + x99 + x105 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 + x123 = 0 := by linear_combination (-1) * h59 + e2
  have e6 : (-1) * x19 = 0 := by linear_combination h18 + (-1) * h17
  have e7 : (-1) * x82 = 0 := by linear_combination h64 + (-1) * h17
  have e8 : (-1) * x6 + x22 + (-1) * x66 + x70 + x82 + (-1) * x86 = 0 := by linear_combination e3 + h17
  have e9 : x23 + x27 + (-1) * x31 + x51 + (-1) * x55 + (-1) * x59 + x63 + x83 + (-1) * x87 + (-1) * x91 + x95 + (-1) * x115 + x119 + x123 + (-1) * x127 = 0 := by linear_combination (-1) * h83 + (-1) * e6
  have e10 : x1 + (-1) * x9 + x11 + (-1) * x17 + x25 + (-1) * x27 + (-1) * x33 + x35 + x41 + (-1) * x43 + x49 + (-1) * x51 + (-1) * x57 + x59 + (-1) * x65 + x67 + x73 + (-1) * x75 + x81 + (-1) * x83 + (-1) * x89 + x91 + x97 + (-1) * x99 + (-1) * x105 + x107 + (-1) * x113 + x115 + x121 + (-1) * x123 = 0 := by linear_combination (-1) * e5 + e6
  have e11 : (-1) * x8 + x9 + x10 + (-1) * x11 + x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + (-1) * x56 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + (-1) * x104 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e1 + e0
  have e12 : (-1) * x23 + x31 + (-1) * x51 + x55 + x59 + (-1) * x63 + (-1) * x83 + x87 + x91 + (-1) * x95 + x115 + (-1) * x119 + (-1) * x123 + x127 = 0 := by linear_combination (-1) * e9 + (-1) * e0
  have e13 : (-1) * x1 + x9 + (-1) * x11 + x17 + (-1) * x25 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + x99 + x105 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 + x123 = 0 := by linear_combination (-1) * e10 + e0
  have e14 : (-1) * x4 + (-1) * x8 + x12 + (-1) * x16 + x20 + x24 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination h33 + (-1) * h0
  have e15 : (-1) * x4 + (-1) * x8 + x12 + (-1) * x32 + x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + (-1) * x104 + x108 = 0 := by linear_combination h40 + (-1) * h0
  have e16 : (-1) * x4 + (-1) * x64 + x68 = 0 := by linear_combination h84 + (-1) * h0
  have e17 : (-1) * x32 + x34 + (-1) * x64 + x66 + x96 + (-1) * x98 = 0 := by linear_combination e4 + (-1) * h0
  have e18 : (-1) * x11 = 0 := by linear_combination h10 + (-1) * h9
  have e19 : (-1) * x11 + (-1) * x74 + x75 = 0 := by linear_combination h75 + (-1) * h9
  have e20 : (-1) * x11 + (-1) * x14 + x15 + (-1) * x42 + x43 + x46 + (-1) * x47 + (-1) * x74 + x75 + x78 + (-1) * x79 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination h79 + (-1) * h9
  have e21 : (-1) * x8 + x9 + (-1) * x11 + x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + (-1) * x56 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + (-1) * x104 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e11 + (-1) * h9
  have e22 : (-1) * x17 = 0 := by linear_combination h16 + (-1) * h15
  have e23 : (-1) * x17 + (-1) * x24 + x25 + (-1) * x48 + x49 + x56 + (-1) * x57 = 0 := by linear_combination h57 + (-1) * h15
  have e24 : (-1) * x17 + (-1) * x20 + x21 + (-1) * x48 + x49 + x52 + (-1) * x53 + (-1) * x80 + x81 + x84 + (-1) * x85 + x112 + (-1) * x113 + (-1) * x116 + x117 = 0 := by linear_combination h85 + (-1) * h15
  have e25 : (-1) * x4 + (-1) * x8 + x12 + x20 + x24 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination e14 + h15
  have e26 : x49 + x81 + (-1) * x113 = 0 := by linear_combination (-1) * h48 + (-1) * e22
  have e27 : x1 + (-1) * x9 + x11 + x25 + (-1) * x33 + x35 + x41 + (-1) * x43 + x49 + (-1) * x51 + (-1) * x57 + x59 + (-1) * x65 + x67 + x73 + (-1) * x75 + x81 + (-1) * x83 + (-1) * x89 + x91 + x97 + (-1) * x99 + (-1) * x105 + x107 + (-1) * x113 + x115 + x121 + (-1) * x123 = 0 := by linear_combination (-1) * e13 + (-1) * e22
  have e28 : x24 + (-1) * x25 + x48 + (-1) * x49 + (-1) * x56 + x57 = 0 := by linear_combination (-1) * e23 + e22
  have e29 : x20 + (-1) * x21 + x48 + (-1) * x49 + (-1) * x52 + x53 + x80 + (-1) * x81 + (-1) * x84 + x85 + (-1) * x112 + x113 + x116 + (-1) * x117 = 0 := by linear_combination (-1) * e24 + e22
  have e30 : (-1) * x23 = 0 := by linear_combination h22 + (-1) * h21
  have e31 : x20 + (-1) * x21 + x23 + (-1) * x52 + x53 + x54 + (-1) * x55 + (-1) * x84 + x85 + x86 + (-1) * x87 + x116 + (-1) * x117 + (-1) * x118 + x119 = 0 := by linear_combination h55 + h21
  have e32 : x6 + (-1) * x14 + x30 + (-1) * x38 + x46 + x54 + (-1) * x62 + (-1) * x70 + x78 + x86 + (-1) * x94 + x102 + (-1) * x110 + (-1) * x118 + x126 = 0 := by linear_combination h94 + h21
  have e33 : (-1) * x6 + (-1) * x66 + x70 + x82 + (-1) * x86 = 0 := by linear_combination e8 + (-1) * h21
  have e34 : (-1) * x21 + x29 + (-1) * x31 + x53 + (-1) * x55 + (-1) * x61 + x63 = 0 := by linear_combination (-1) * h34 + e30
  have e35 : (-1) * x7 + x39 + (-1) * x55 + x71 + (-1) * x87 + (-1) * x103 + x119 = 0 := by linear_combination (-1) * h71 + e30
  have e36 : (-1) * x31 + x51 + (-1) * x55 + (-1) * x59 + x63 + x83 + (-1) * x87 + (-1) * x91 + x95 + (-1) * x115 + x119 + x123 + (-1) * x127 = 0 := by linear_combination (-1) * e12 + e30
  have e37 : (-1) * x20 + x21 + x52 + (-1) * x53 + (-1) * x54 + x55 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination (-1) * e31 + (-1) * e30
  have e38 : x32 + (-1) * x33 + (-1) * x34 + x35 + (-1) * x48 + x49 + (-1) * x51 + (-1) * x96 + x97 + x98 + (-1) * x99 + x112 + (-1) * x113 + (-1) * x114 + x115 = 0 := by linear_combination h51 + (-1) * h50
  have e39 : x34 + (-1) * x42 + x58 = 0 := by linear_combination h58 + h50
  have e40 : x32 + (-1) * x34 + (-1) * x48 = 0 := by linear_combination h98 + (-1) * h50
  have e41 : x48 + (-1) * x52 + x54 + (-1) * x56 + x58 + x60 + (-1) * x62 + (-1) * x112 + x114 + x116 + (-1) * x118 + x120 + (-1) * x122 + (-1) * x124 + x126 = 0 := by linear_combination h126 + h50
  have e42 : x32 + (-1) * x33 + (-1) * x40 + x41 + (-1) * x48 + x49 + (-1) * x57 + (-1) * x96 + x97 + x104 + (-1) * x105 + x112 + (-1) * x113 + (-1) * x120 + x121 = 0 := by linear_combination h97 + (-1) * h56
  have e43 : (-1) * x8 + x9 + (-1) * x11 + x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + (-1) * x104 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e21 + h56
  have e44 : x24 + (-1) * x25 + x48 + (-1) * x49 + x57 = 0 := by linear_combination e28 + h56
  have e45 : x48 + (-1) * x52 + x54 + x58 + x60 + (-1) * x62 + (-1) * x112 + x114 + x116 + (-1) * x118 + x120 + (-1) * x122 + (-1) * x124 + x126 = 0 := by linear_combination e41 + h56
  have e46 : x33 + (-1) * x35 + (-1) * x37 + x39 + (-1) * x41 + x43 + x45 + (-1) * x47 + (-1) * x97 + x101 + (-1) * x103 + x105 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination h61 + (-1) * h99
  have e47 : x34 + (-1) * x35 + (-1) * x38 + x39 + (-1) * x42 + x43 + x46 + (-1) * x47 + (-1) * x98 + x102 + (-1) * x103 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination h107 + (-1) * h99
  have e48 : x1 + (-1) * x9 + x11 + x25 + (-1) * x33 + x35 + x41 + (-1) * x43 + x49 + (-1) * x51 + (-1) * x57 + x59 + (-1) * x65 + x67 + x73 + (-1) * x75 + x81 + (-1) * x83 + (-1) * x89 + x91 + x97 + (-1) * x105 + x107 + (-1) * x113 + x115 + x121 + (-1) * x123 = 0 := by linear_combination e27 + h99
  have e49 : x32 + (-1) * x33 + (-1) * x34 + x35 + (-1) * x48 + x49 + (-1) * x51 + (-1) * x96 + x97 + x98 + x112 + (-1) * x113 + (-1) * x114 + x115 = 0 := by linear_combination e38 + h99
  have e50 : x8 + (-1) * x9 + (-1) * x40 + x41 + (-1) * x72 + x73 + (-1) * x105 = 0 := by linear_combination h105 + (-1) * h104
  have e51 : (-1) * x4 + (-1) * x8 + x12 + (-1) * x32 + x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e15 + h104
  have e52 : x32 + (-1) * x33 + (-1) * x40 + x41 + (-1) * x48 + x49 + (-1) * x57 + (-1) * x96 + x97 + (-1) * x105 + x112 + (-1) * x113 + (-1) * x120 + x121 = 0 := by linear_combination e42 + (-1) * h104
  have e53 : (-1) * x8 + x9 + (-1) * x11 + x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e43 + h104
  have e54 : (-1) * x5 = 0 := by linear_combination h4 + (-1) * h3
  have e55 : (-1) * x6 + (-1) * x12 + x14 + (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + x76 + (-1) * x78 + x100 + (-1) * x102 + (-1) * x108 + x110 = 0 := by linear_combination h109 + (-1) * h3
  have e56 : (-1) * x64 + x68 = 0 := by linear_combination e16 + h3
  have e57 : (-1) * x8 + x12 + x20 + x24 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination e25 + h3
  have e58 : (-1) * x8 + x12 + (-1) * x32 + x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e51 + h3
  have e59 : x21 + x69 + (-1) * x85 = 0 := by linear_combination (-1) * h69 + (-1) * e54
  have e60 : (-1) * x7 = 0 := by linear_combination h6 + (-1) * h5
  have e61 : (-1) * x38 + (-1) * x70 + x102 = 0 := by linear_combination h38 + (-1) * h5
  have e62 : (-1) * x14 + x30 + (-1) * x38 + x46 + x54 + (-1) * x62 + (-1) * x70 + x78 + x86 + (-1) * x94 + x102 + (-1) * x110 + (-1) * x118 + x126 = 0 := by linear_combination e32 + (-1) * h5
  have e63 : (-1) * x66 + x70 + x82 + (-1) * x86 = 0 := by linear_combination e33 + h5
  have e64 : (-1) * x12 + x14 + (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + x76 + (-1) * x78 + x100 + (-1) * x102 + (-1) * x108 + x110 = 0 := by linear_combination e55 + h5
  have e65 : (-1) * x39 + x55 + (-1) * x71 + x87 + x103 + (-1) * x119 = 0 := by linear_combination (-1) * e35 + e60
  have e66 : (-1) * x9 = 0 := by linear_combination h8 + (-1) * h7
  have e67 : (-1) * x9 + (-1) * x40 + x41 + (-1) * x72 + x73 + (-1) * x105 = 0 := by linear_combination e50 + (-1) * h7
  have e68 : x9 + (-1) * x11 + x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e53 + h7
  have e69 : x12 + x20 + x24 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination e57 + h7
  have e70 : x12 + (-1) * x32 + x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e58 + h7
  have e71 : x11 + x13 + (-1) * x15 + x41 + (-1) * x43 + (-1) * x45 + x47 + x73 + (-1) * x75 + (-1) * x77 + x79 + (-1) * x105 + x107 + x109 + (-1) * x111 = 0 := by linear_combination (-1) * h77 + (-1) * e66
  have e72 : (-1) * x1 + (-1) * x11 + (-1) * x25 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + x105 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 + x123 = 0 := by linear_combination (-1) * e48 + e66
  have e73 : x40 + (-1) * x41 + x72 + (-1) * x73 + x105 = 0 := by linear_combination (-1) * e67 + e66
  have e74 : x11 + (-1) * x12 + x13 + x14 + (-1) * x15 + (-1) * x24 + x25 + x28 + (-1) * x29 + (-1) * x30 + x31 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + x88 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e68 + (-1) * e66
  have e75 : x74 + (-1) * x75 = 0 := by linear_combination (-1) * e19 + e18
  have e76 : x14 + (-1) * x15 + x42 + (-1) * x43 + (-1) * x46 + x47 + x74 + (-1) * x75 + (-1) * x78 + x79 + (-1) * x106 + x107 + x110 + (-1) * x111 = 0 := by linear_combination (-1) * e20 + e18
  have e77 : (-1) * x13 + x15 + (-1) * x41 + x43 + x45 + (-1) * x47 + (-1) * x73 + x75 + x77 + (-1) * x79 + x105 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination (-1) * e71 + (-1) * e18
  have e78 : x1 + x25 + (-1) * x33 + x35 + x41 + (-1) * x43 + x49 + (-1) * x51 + (-1) * x57 + x59 + (-1) * x65 + x67 + x73 + (-1) * x75 + x81 + (-1) * x83 + (-1) * x89 + x91 + x97 + (-1) * x105 + x107 + (-1) * x113 + x115 + x121 + (-1) * x123 = 0 := by linear_combination (-1) * e72 + e18
  have e79 : x12 + (-1) * x13 + (-1) * x14 + x15 + x24 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e74 + (-1) * e18
  have e80 : (-1) * x21 = 0 := by linear_combination h20 + (-1) * h19
  have e81 : (-1) * x52 = 0 := by linear_combination h52 + (-1) * h19
  have e82 : (-1) * x21 + x48 + (-1) * x49 + (-1) * x52 + x53 + x80 + (-1) * x81 + (-1) * x84 + x85 + (-1) * x112 + x113 + x116 + (-1) * x117 = 0 := by linear_combination e29 + (-1) * h19
  have e83 : x21 + x52 + (-1) * x53 + (-1) * x54 + x55 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination e37 + h19
  have e84 : x12 + x24 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination e69 + (-1) * h19
  have e85 : (-1) * x29 + x31 + (-1) * x53 + x55 + x61 + (-1) * x63 = 0 := by linear_combination (-1) * e34 + e80
  have e86 : (-1) * x69 + x85 = 0 := by linear_combination (-1) * e59 + (-1) * e80
  have e87 : (-1) * x48 + x49 + x52 + (-1) * x53 + (-1) * x80 + x81 + x84 + (-1) * x85 + x112 + (-1) * x113 + (-1) * x116 + x117 = 0 := by linear_combination (-1) * e82 + e80
  have e88 : (-1) * x52 + x53 + x54 + (-1) * x55 + (-1) * x84 + x85 + x86 + (-1) * x87 + x116 + (-1) * x117 + (-1) * x118 + x119 = 0 := by linear_combination (-1) * e83 + (-1) * e80
  have e89 : (-1) * x36 + x37 + x38 + (-1) * x39 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x53 + (-1) * x54 + x55 + (-1) * x60 + x61 + x62 + (-1) * x63 = 0 := by linear_combination (-1) * h39 + e81
  have e90 : (-1) * x48 + (-1) * x54 + (-1) * x58 + (-1) * x60 + x62 + x112 + (-1) * x114 + (-1) * x116 + x118 + (-1) * x120 + x122 + x124 + (-1) * x126 = 0 := by linear_combination (-1) * e45 + e81
  have e91 : x48 + (-1) * x49 + x53 + x80 + (-1) * x81 + (-1) * x84 + x85 + (-1) * x112 + x113 + x116 + (-1) * x117 = 0 := by linear_combination (-1) * e87 + (-1) * e81
  have e92 : (-1) * x53 + (-1) * x54 + x55 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination (-1) * e88 + e81
  have e93 : (-1) * x25 = 0 := by linear_combination h24 + (-1) * h23
  have e94 : (-1) * x88 = 0 := by linear_combination h88 + (-1) * h23
  have e95 : (-1) * x25 + x48 + (-1) * x49 + x57 = 0 := by linear_combination e44 + (-1) * h23
  have e96 : x12 + (-1) * x13 + (-1) * x14 + x15 + (-1) * x25 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + (-1) * x88 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e79 + (-1) * h23
  have e97 : x12 + (-1) * x28 + (-1) * x64 + x68 + x72 + (-1) * x76 + x80 + (-1) * x84 + (-1) * x88 + x92 = 0 := by linear_combination e84 + (-1) * h23
  have e98 : (-1) * x1 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + x105 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 + x123 = 0 := by linear_combination (-1) * e78 + (-1) * e93
  have e99 : (-1) * x48 + x49 + (-1) * x57 = 0 := by linear_combination (-1) * e95 + e93
  have e100 : (-1) * x12 + x13 + x14 + (-1) * x15 + x28 + (-1) * x29 + (-1) * x30 + x31 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + x88 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e96 + e93
  have e101 : (-1) * x64 + x72 + x80 = 0 := by linear_combination (-1) * h92 + (-1) * e94
  have e102 : (-1) * x64 + x65 + x66 + (-1) * x67 + x68 + (-1) * x69 + (-1) * x70 + x71 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x80 + (-1) * x81 + (-1) * x82 + x83 + (-1) * x84 + x85 + x86 + (-1) * x87 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 = 0 := by linear_combination (-1) * h95 + (-1) * e94
  have e103 : (-1) * x12 + x28 + x64 + (-1) * x68 + (-1) * x72 + x76 + (-1) * x80 + x84 + (-1) * x92 = 0 := by linear_combination (-1) * e97 + e94
  have e104 : x12 + (-1) * x13 + (-1) * x14 + x15 + (-1) * x28 + x29 + x30 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e100 + (-1) * e94
  have e105 : (-1) * x31 = 0 := by linear_combination h30 + (-1) * h29
  have e106 : x28 + (-1) * x29 + x31 + (-1) * x60 + x61 + x62 + (-1) * x63 = 0 := by linear_combination h43 + h29
  have e107 : x12 + (-1) * x14 + (-1) * x28 + (-1) * x44 + x46 + x60 + (-1) * x62 + (-1) * x76 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + (-1) * x124 + x126 = 0 := by linear_combination h60 + (-1) * h29
  have e108 : (-1) * x14 + (-1) * x38 + x46 + x54 + (-1) * x62 + (-1) * x70 + x78 + x86 + (-1) * x94 + x102 + (-1) * x110 + (-1) * x118 + x126 = 0 := by linear_combination e62 + (-1) * h29
  have e109 : x12 + (-1) * x13 + (-1) * x14 + x15 + (-1) * x28 + x29 + (-1) * x31 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e104 + (-1) * h29
  have e110 : (-1) * x51 + x55 + x59 + (-1) * x63 + (-1) * x83 + x87 + x91 + (-1) * x95 + x115 + (-1) * x119 + (-1) * x123 + x127 = 0 := by linear_combination (-1) * e36 + e105
  have e111 : x29 + x53 + (-1) * x55 + (-1) * x61 + x63 = 0 := by linear_combination (-1) * e85 + (-1) * e105
  have e112 : (-1) * x28 + x29 + x60 + (-1) * x61 + (-1) * x62 + x63 = 0 := by linear_combination (-1) * e106 + (-1) * e105
  have e113 : (-1) * x12 + x13 + x14 + (-1) * x15 + x28 + (-1) * x29 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e109 + e105
  have e114 : (-1) * x80 + x84 + (-1) * x86 = 0 := by linear_combination (-1) * h72 + e7
  have e115 : x83 + x90 + (-1) * x91 + x114 + (-1) * x115 + (-1) * x122 + x123 = 0 := by linear_combination (-1) * h91 + (-1) * e7
  have e116 : (-1) * x66 + x70 + (-1) * x86 + x98 + (-1) * x102 + (-1) * x114 + x118 = 0 := by linear_combination (-1) * h102 + e7
  have e117 : x66 + (-1) * x70 + x86 = 0 := by linear_combination (-1) * e63 + (-1) * e7
  have e118 : x64 + (-1) * x65 + (-1) * x66 + x67 + (-1) * x68 + x69 + x70 + (-1) * x71 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + x81 + (-1) * x83 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 = 0 := by linear_combination (-1) * e102 + e7
  have e119 : (-1) * x13 = 0 := by linear_combination h12 + (-1) * h11
  have e120 : x14 + (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + x76 + (-1) * x78 + x100 + (-1) * x102 + (-1) * x108 + x110 = 0 := by linear_combination e64 + h11
  have e121 : (-1) * x32 + x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e70 + (-1) * h11
  have e122 : x28 + x64 + (-1) * x68 + (-1) * x72 + x76 + (-1) * x80 + x84 + (-1) * x92 = 0 := by linear_combination e103 + h11
  have e123 : (-1) * x14 + (-1) * x28 + (-1) * x44 + x46 + x60 + (-1) * x62 + (-1) * x76 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + (-1) * x124 + x126 = 0 := by linear_combination e107 + (-1) * h11
  have e124 : x13 + x14 + (-1) * x15 + x28 + (-1) * x29 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination e113 + h11
  have e125 : x45 = 0 := by linear_combination (-1) * h45 + (-1) * e119
  have e126 : (-1) * x15 + x41 + (-1) * x43 + (-1) * x45 + x47 + x73 + (-1) * x75 + (-1) * x77 + x79 + (-1) * x105 + x107 + x109 + (-1) * x111 = 0 := by linear_combination (-1) * e77 + e119
  have e127 : (-1) * x14 + x15 + (-1) * x28 + x29 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e124 + (-1) * e119
  have e128 : (-1) * x15 = 0 := by linear_combination h14 + (-1) * h13
  have e129 : (-1) * x15 + x42 + (-1) * x43 + (-1) * x46 + x47 + x74 + (-1) * x75 + (-1) * x78 + x79 + (-1) * x106 + x107 + x110 + (-1) * x111 = 0 := by linear_combination e76 + (-1) * h13
  have e130 : (-1) * x38 + x46 + x54 + (-1) * x62 + (-1) * x70 + x78 + x86 + (-1) * x94 + x102 + (-1) * x110 + (-1) * x118 + x126 = 0 := by linear_combination e108 + h13
  have e131 : (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + x76 + (-1) * x78 + x100 + (-1) * x102 + (-1) * x108 + x110 = 0 := by linear_combination e120 + (-1) * h13
  have e132 : (-1) * x28 + (-1) * x44 + x46 + x60 + (-1) * x62 + (-1) * x76 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + (-1) * x124 + x126 = 0 := by linear_combination e123 + h13
  have e133 : x15 + (-1) * x28 + x29 + x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e127 + h13
  have e134 : (-1) * x41 + x43 + x45 + (-1) * x47 + (-1) * x73 + x75 + x77 + (-1) * x79 + x105 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination (-1) * e126 + e128
  have e135 : (-1) * x42 + x43 + x46 + (-1) * x47 + (-1) * x74 + x75 + x78 + (-1) * x79 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination (-1) * e129 + e128
  have e136 : x28 + (-1) * x29 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e133 + (-1) * e128
  have e137 : (-1) * x29 = 0 := by linear_combination h28 + (-1) * h27
  have e138 : (-1) * x29 + (-1) * x92 + x93 = 0 := by linear_combination h93 + (-1) * h27
  have e139 : x29 + x60 + (-1) * x61 + (-1) * x62 + x63 = 0 := by linear_combination e112 + h27
  have e140 : x64 + (-1) * x68 + (-1) * x72 + x76 + (-1) * x80 + x84 + (-1) * x92 = 0 := by linear_combination e122 + (-1) * h27
  have e141 : (-1) * x44 + x46 + x60 + (-1) * x62 + (-1) * x76 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + (-1) * x124 + x126 = 0 := by linear_combination e132 + h27
  have e142 : (-1) * x29 + (-1) * x40 + x41 + x42 + (-1) * x43 + x44 + (-1) * x45 + (-1) * x46 + x47 + (-1) * x57 + (-1) * x58 + x59 + (-1) * x60 + x61 + x62 + (-1) * x63 + (-1) * x72 + x73 + x74 + (-1) * x75 + x76 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x105 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x123 + x124 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination e136 + (-1) * h27
  have e143 : (-1) * x53 + x55 + x61 + (-1) * x63 = 0 := by linear_combination (-1) * e111 + (-1) * e137
  have e144 : x92 + (-1) * x93 = 0 := by linear_combination (-1) * e138 + e137
  have e145 : (-1) * x60 + x61 + x62 + (-1) * x63 = 0 := by linear_combination (-1) * e139 + (-1) * e137
  have e146 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + (-1) * x124 + x125 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e142 + e137
  have e147 : (-1) * x33 + (-1) * x48 + x49 = 0 := by linear_combination h49 + (-1) * h32
  have e148 : x34 + (-1) * x64 + x66 + x96 + (-1) * x98 = 0 := by linear_combination e17 + h32
  have e149 : (-1) * x34 + (-1) * x48 = 0 := by linear_combination e40 + (-1) * h32
  have e150 : (-1) * x33 + (-1) * x34 + x35 + (-1) * x48 + x49 + (-1) * x51 + (-1) * x96 + x97 + x98 + x112 + (-1) * x113 + (-1) * x114 + x115 = 0 := by linear_combination e49 + (-1) * h32
  have e151 : (-1) * x33 + (-1) * x40 + x41 + (-1) * x48 + x49 + (-1) * x57 + (-1) * x96 + x97 + (-1) * x105 + x112 + (-1) * x113 + (-1) * x120 + x121 = 0 := by linear_combination e52 + (-1) * h32
  have e152 : x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + (-1) * x76 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e121 + h32
  have e153 : x120 + (-1) * x122 + x126 = 0 := by linear_combination h42 + h124
  have e154 : x76 + (-1) * x92 + (-1) * x108 = 0 := by linear_combination h108 + (-1) * h124
  have e155 : x100 + (-1) * x102 + (-1) * x108 + x110 + (-1) * x116 + x118 + (-1) * x126 = 0 := by linear_combination h110 + (-1) * h124
  have e156 : (-1) * x48 + (-1) * x54 + (-1) * x58 + (-1) * x60 + x62 + x112 + (-1) * x114 + (-1) * x116 + x118 + (-1) * x120 + x122 + (-1) * x126 = 0 := by linear_combination e90 + (-1) * h124
  have e157 : (-1) * x44 + x46 + x60 + (-1) * x62 + (-1) * x76 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + x126 = 0 := by linear_combination e141 + h124
  have e158 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + (-1) * x76 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e146 + h124
  have e159 : x64 + (-1) * x65 + (-1) * x66 + x67 + (-1) * x68 + x69 + x70 + (-1) * x71 + (-1) * x72 + x73 + x74 + (-1) * x75 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + x81 + (-1) * x83 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 = 0 := by linear_combination e118 + (-1) * h76
  have e160 : (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + (-1) * x78 + x100 + (-1) * x102 + (-1) * x108 + x110 = 0 := by linear_combination e131 + (-1) * h76
  have e161 : x64 + (-1) * x68 + (-1) * x72 + (-1) * x80 + x84 + (-1) * x92 = 0 := by linear_combination e140 + (-1) * h76
  have e162 : x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + x96 + (-1) * x100 + x108 = 0 := by linear_combination e152 + h76
  have e163 : (-1) * x92 + (-1) * x108 = 0 := by linear_combination e154 + (-1) * h76
  have e164 : (-1) * x44 + x46 + x60 + (-1) * x62 + x78 + x92 + (-1) * x94 + x108 + (-1) * x110 + x126 = 0 := by linear_combination e157 + h76
  have e165 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x45 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e158 + h76
  have e166 : x40 + (-1) * x41 + (-1) * x44 = 0 := by linear_combination h37 + (-1) * e125
  have e167 : x36 + (-1) * x37 + (-1) * x44 = 0 := by linear_combination h41 + (-1) * e125
  have e168 : x41 + (-1) * x57 + x61 + (-1) * x105 + x109 + x121 + (-1) * x125 = 0 := by linear_combination h46 + e125
  have e169 : x33 + (-1) * x37 + (-1) * x41 + (-1) * x49 + x53 + x57 + (-1) * x61 = 0 := by linear_combination h54 + (-1) * e125
  have e170 : (-1) * x47 + (-1) * x61 + x63 + (-1) * x109 + x111 + x125 + (-1) * x127 = 0 := by linear_combination h120 + (-1) * e125
  have e171 : x33 + (-1) * x35 + (-1) * x37 + x39 + (-1) * x41 + x43 + (-1) * x47 + (-1) * x97 + x101 + (-1) * x103 + x105 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination e46 + (-1) * e125
  have e172 : (-1) * x36 + x37 + x38 + (-1) * x39 + x44 + (-1) * x46 + x47 + (-1) * x53 + (-1) * x54 + x55 + (-1) * x60 + x61 + x62 + (-1) * x63 = 0 := by linear_combination e89 + e125
  have e173 : (-1) * x41 + x43 + (-1) * x47 + (-1) * x73 + x75 + x77 + (-1) * x79 + x105 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination e134 + (-1) * e125
  have e174 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x63 + x72 + (-1) * x73 + (-1) * x74 + x75 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e165 + (-1) * e125
  have e175 : x46 + (-1) * x47 + (-1) * x62 = 0 := by linear_combination h63 + (-1) * h62
  have e176 : x53 + (-1) * x55 + (-1) * x61 + (-1) * x117 + x119 + x125 + (-1) * x127 = 0 := by linear_combination h111 + (-1) * h62
  have e177 : x54 + (-1) * x55 + (-1) * x62 + (-1) * x118 + x119 + x126 + (-1) * x127 = 0 := by linear_combination h127 + (-1) * h62
  have e178 : (-1) * x51 + x55 + x59 + (-1) * x83 + x87 + x91 + (-1) * x95 + x115 + (-1) * x119 + (-1) * x123 + x127 = 0 := by linear_combination e110 + h62
  have e179 : (-1) * x53 + x55 + x61 = 0 := by linear_combination e143 + h62
  have e180 : (-1) * x60 + x61 + x62 = 0 := by linear_combination e145 + h62
  have e181 : (-1) * x47 + (-1) * x61 + (-1) * x109 + x111 + x125 + (-1) * x127 = 0 := by linear_combination e170 + (-1) * h62
  have e182 : (-1) * x36 + x37 + x38 + (-1) * x39 + x44 + (-1) * x46 + x47 + (-1) * x53 + (-1) * x54 + x55 + (-1) * x60 + x61 + x62 = 0 := by linear_combination e172 + h62
  have e183 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + (-1) * x73 + (-1) * x74 + x75 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x123 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e174 + (-1) * h62
  have e184 : x75 + (-1) * x79 + (-1) * x91 + x95 + (-1) * x107 + x111 + (-1) * x127 = 0 := by linear_combination h67 + (-1) * h122
  have e185 : x89 + (-1) * x91 + (-1) * x121 = 0 := by linear_combination h90 + (-1) * h122
  have e186 : x105 + (-1) * x107 + (-1) * x109 + x111 + (-1) * x121 + x125 + (-1) * x127 = 0 := by linear_combination h106 + (-1) * h122
  have e187 : x112 + (-1) * x113 + (-1) * x114 + x115 + (-1) * x120 + x121 + x122 = 0 := by linear_combination h115 + h122
  have e188 : x106 + (-1) * x107 + (-1) * x110 + x111 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination h123 + (-1) * h122
  have e189 : (-1) * x1 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + x105 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 = 0 := by linear_combination e98 + (-1) * h122
  have e190 : x83 + x90 + (-1) * x91 + x114 + (-1) * x115 + (-1) * x122 = 0 := by linear_combination e115 + (-1) * h122
  have e191 : (-1) * x51 + x55 + x59 + (-1) * x83 + x87 + x91 + (-1) * x95 + x115 + (-1) * x119 + x127 = 0 := by linear_combination e178 + h122
  have e192 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + (-1) * x73 + (-1) * x74 + x75 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x105 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e183 + (-1) * h122
  have e193 : x65 + (-1) * x69 + (-1) * x73 + x77 + (-1) * x97 + x101 + (-1) * x109 = 0 := by linear_combination h65 + (-1) * h73
  have e194 : x65 + (-1) * x69 + (-1) * x73 + x77 + (-1) * x81 + x85 + x89 + (-1) * x93 + (-1) * x97 + x101 + (-1) * x109 + x113 + (-1) * x117 + (-1) * x121 + x125 = 0 := by linear_combination h80 + (-1) * h73
  have e195 : x40 + (-1) * x41 + x72 + (-1) * x73 = 0 := by linear_combination e73 + (-1) * h73
  have e196 : (-1) * x33 + (-1) * x40 + x41 + (-1) * x48 + x49 + (-1) * x57 + (-1) * x96 + x97 + x112 + (-1) * x113 + (-1) * x120 + x121 = 0 := by linear_combination e151 + h73
  have e197 : x41 + (-1) * x57 + x61 + x109 + x121 + (-1) * x125 = 0 := by linear_combination e168 + h73
  have e198 : x33 + (-1) * x35 + (-1) * x37 + x39 + (-1) * x41 + x43 + (-1) * x47 + (-1) * x97 + x101 + (-1) * x103 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination e171 + (-1) * h73
  have e199 : (-1) * x41 + x43 + (-1) * x47 + (-1) * x73 + x75 + x77 + (-1) * x79 + (-1) * x107 + (-1) * x109 + x111 = 0 := by linear_combination e173 + (-1) * h73
  have e200 : (-1) * x107 + (-1) * x109 + x111 + (-1) * x121 + x125 + (-1) * x127 = 0 := by linear_combination e186 + (-1) * h73
  have e201 : (-1) * x1 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + (-1) * x107 + x113 + (-1) * x115 + (-1) * x121 = 0 := by linear_combination e189 + (-1) * h73
  have e202 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + (-1) * x73 + (-1) * x74 + x75 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e192 + (-1) * h73
  have e203 : x49 + (-1) * x51 + (-1) * x53 + x55 + x115 + x117 + (-1) * x119 = 0 := by linear_combination h35 + h112
  have e204 : x80 + (-1) * x81 + (-1) * x112 = 0 := by linear_combination h81 + (-1) * h112
  have e205 : x49 + (-1) * x53 + (-1) * x57 + x61 + x117 + x121 + (-1) * x125 = 0 := by linear_combination h116 + h112
  have e206 : x49 + x81 = 0 := by linear_combination e26 + h112
  have e207 : x48 + (-1) * x49 + x53 + x80 + (-1) * x81 + (-1) * x84 + x85 + (-1) * x112 + x116 + (-1) * x117 = 0 := by linear_combination e91 + (-1) * h112
  have e208 : (-1) * x33 + (-1) * x34 + x35 + (-1) * x48 + x49 + (-1) * x51 + (-1) * x96 + x97 + x98 + x112 + (-1) * x114 + x115 = 0 := by linear_combination e150 + h112
  have e209 : x112 + (-1) * x114 + x115 + (-1) * x120 + x121 + x122 = 0 := by linear_combination e187 + h112
  have e210 : x65 + (-1) * x69 + (-1) * x73 + x77 + (-1) * x81 + x85 + x89 + (-1) * x93 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x117 + (-1) * x121 + x125 = 0 := by linear_combination e194 + (-1) * h112
  have e211 : (-1) * x33 + (-1) * x40 + x41 + (-1) * x48 + x49 + (-1) * x57 + (-1) * x96 + x97 + x112 + (-1) * x120 + x121 = 0 := by linear_combination e196 + h112
  have e212 : (-1) * x1 + x33 + (-1) * x35 + (-1) * x41 + x43 + (-1) * x49 + x51 + x57 + (-1) * x59 + x65 + (-1) * x67 + (-1) * x73 + x75 + (-1) * x81 + x83 + x89 + (-1) * x91 + (-1) * x97 + (-1) * x107 + (-1) * x115 + (-1) * x121 = 0 := by linear_combination e201 + (-1) * h112
  have e213 : (-1) * x42 + x43 + x46 + (-1) * x47 + x78 + (-1) * x79 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination e135 + e75
  have e214 : x64 + (-1) * x65 + (-1) * x66 + x67 + (-1) * x68 + x69 + x70 + (-1) * x71 + (-1) * x72 + x73 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + x81 + (-1) * x83 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x89 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 = 0 := by linear_combination e159 + (-1) * e75
  have e215 : x40 + (-1) * x41 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + x58 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + (-1) * x73 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e202 + e75
  have e216 : x34 + (-1) * x42 + (-1) * x48 + (-1) * x54 + (-1) * x60 + x62 + x112 + (-1) * x114 + (-1) * x116 + x118 + (-1) * x120 + x122 + (-1) * x126 = 0 := by linear_combination e156 + e39
  have e217 : (-1) * x34 + x40 + (-1) * x41 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + (-1) * x73 + x77 + x78 + (-1) * x79 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 + x106 + (-1) * x107 + x108 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x125 + x126 + (-1) * x127 = 0 := by linear_combination e215 + (-1) * e39
  have e218 : x64 + (-1) * x70 + x86 + (-1) * x98 + x102 + x114 + (-1) * x118 = 0 := by linear_combination (-1) * e116 + h66
  have e219 : (-1) * x64 + x70 + (-1) * x86 = 0 := by linear_combination (-1) * e117 + (-1) * h66
  have e220 : (-1) * x34 + (-1) * x96 + x98 = 0 := by linear_combination (-1) * e148 + (-1) * h66
  have e221 : x65 + (-1) * x67 + x68 + (-1) * x69 + (-1) * x70 + x71 + x72 + (-1) * x73 + x77 + x78 + (-1) * x79 + x80 + (-1) * x81 + x83 + (-1) * x84 + x85 + x86 + (-1) * x87 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 = 0 := by linear_combination (-1) * e214 + h66
  have e222 : x49 + x80 + (-1) * x112 = 0 := by linear_combination e204 + e206
  have e223 : x48 + x53 + x80 + (-1) * x84 + x85 + (-1) * x112 + x116 + (-1) * x117 = 0 := by linear_combination e207 + e206
  have e224 : x49 + x65 + (-1) * x69 + (-1) * x73 + x77 + x85 + x89 + (-1) * x93 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x117 + (-1) * x121 + x125 = 0 := by linear_combination e210 + e206
  have e225 : x49 + x65 + (-1) * x67 + x68 + (-1) * x69 + (-1) * x70 + x71 + x72 + (-1) * x73 + x77 + x78 + (-1) * x79 + x80 + x83 + (-1) * x84 + x85 + x86 + (-1) * x87 + x89 + x90 + (-1) * x91 + x92 + (-1) * x93 + (-1) * x94 + x95 = 0 := by linear_combination e221 + e206
  have e226 : (-1) * x73 + x91 + x121 = 0 := by linear_combination (-1) * e185 + (-1) * h89
  have e227 : x34 + (-1) * x40 + x41 + (-1) * x43 + x44 + (-1) * x46 + x47 + (-1) * x57 + x59 + (-1) * x60 + x61 + x62 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x125 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e217 + (-1) * h89
  have e228 : (-1) * x49 + (-1) * x65 + x69 + (-1) * x77 + (-1) * x85 + x93 + x97 + (-1) * x101 + x109 + x117 + x121 + (-1) * x125 = 0 := by linear_combination (-1) * e224 + (-1) * h89
  have e229 : (-1) * x49 + (-1) * x65 + x67 + (-1) * x68 + x69 + x70 + (-1) * x71 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + (-1) * x83 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x90 + x91 + (-1) * x92 + x93 + x94 + (-1) * x95 = 0 := by linear_combination (-1) * e225 + (-1) * h89
  have e230 : x92 + (-1) * x125 = 0 := by linear_combination e144 + h125
  have e231 : x34 + (-1) * x40 + x41 + (-1) * x43 + x44 + (-1) * x46 + x47 + (-1) * x57 + x59 + (-1) * x60 + x61 + x62 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x90 + x91 + (-1) * x92 + x94 + (-1) * x95 + (-1) * x106 + x107 + (-1) * x108 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x126 + x127 = 0 := by linear_combination e227 + (-1) * h125
  have e232 : (-1) * x49 + (-1) * x65 + x69 + (-1) * x77 + (-1) * x85 + x97 + (-1) * x101 + x109 + x117 + x121 = 0 := by linear_combination e228 + (-1) * h125
  have e233 : (-1) * x49 + (-1) * x65 + x67 + (-1) * x68 + x69 + x70 + (-1) * x71 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + (-1) * x83 + x84 + (-1) * x85 + (-1) * x86 + x87 + (-1) * x90 + x91 + (-1) * x92 + x94 + (-1) * x95 + x125 = 0 := by linear_combination e229 + (-1) * h125
  have e234 : (-1) * x68 + x71 + x101 + (-1) * x103 = 0 := by linear_combination (-1) * h101 + (-1) * h86
  have e235 : x68 + (-1) * x85 = 0 := by linear_combination (-1) * e86 + h86
  have e236 : (-1) * x65 + x68 + x73 + (-1) * x77 + x97 + (-1) * x101 + x109 = 0 := by linear_combination (-1) * e193 + h86
  have e237 : x49 + x65 + (-1) * x68 + x77 + x85 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination (-1) * e232 + (-1) * h86
  have e238 : x49 + x65 + (-1) * x67 + (-1) * x70 + x71 + x72 + x77 + x78 + (-1) * x79 + x80 + x83 + (-1) * x84 + x85 + x86 + (-1) * x87 + x90 + (-1) * x91 + x92 + (-1) * x94 + x95 + (-1) * x125 = 0 := by linear_combination (-1) * e233 + (-1) * h86
  have e239 : (-1) * x53 + (-1) * x54 + x55 + x84 + (-1) * x86 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination e92 + h68
  have e240 : x48 + x53 + x80 + (-1) * x84 + x87 + (-1) * x112 + x116 + (-1) * x117 = 0 := by linear_combination e223 + (-1) * h68
  have e241 : x68 + (-1) * x87 = 0 := by linear_combination e235 + h68
  have e242 : x49 + x65 + (-1) * x68 + x77 + x87 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination e237 + (-1) * h68
  have e243 : x49 + x65 + (-1) * x67 + (-1) * x70 + x71 + x72 + x77 + x78 + (-1) * x79 + x80 + x83 + (-1) * x84 + x86 + x90 + (-1) * x91 + x92 + (-1) * x94 + x95 + (-1) * x125 = 0 := by linear_combination e238 + (-1) * h68
  have e244 : (-1) * x67 + (-1) * x68 + x71 + x75 + (-1) * x79 + x83 + (-1) * x91 + x95 = 0 := by linear_combination (-1) * h74 + (-1) * e241
  have e245 : x39 + (-1) * x55 + (-1) * x68 + x71 + (-1) * x103 + x119 = 0 := by linear_combination (-1) * e65 + (-1) * e241
  have e246 : x51 + (-1) * x55 + (-1) * x59 + (-1) * x68 + x83 + (-1) * x91 + x95 + (-1) * x115 + x119 + (-1) * x127 = 0 := by linear_combination (-1) * e191 + (-1) * e241
  have e247 : (-1) * x48 + (-1) * x53 + (-1) * x68 + (-1) * x80 + x84 + x112 + (-1) * x116 + x117 = 0 := by linear_combination (-1) * e240 + (-1) * e241
  have e248 : (-1) * x49 + (-1) * x65 + (-1) * x77 + x97 + (-1) * x101 + x109 + x117 + x121 = 0 := by linear_combination (-1) * e242 + (-1) * e241
  have e249 : (-1) * x64 + x68 + x72 + x80 + (-1) * x84 + (-1) * x108 = 0 := by linear_combination (-1) * e161 + e163
  have e250 : x44 + (-1) * x46 + (-1) * x60 + x62 + (-1) * x78 + x94 + x110 + (-1) * x126 = 0 := by linear_combination (-1) * e164 + (-1) * e163
  have e251 : x108 + x125 = 0 := by linear_combination (-1) * e230 + (-1) * e163
  have e252 : (-1) * x34 + x40 + (-1) * x41 + x43 + (-1) * x44 + x46 + (-1) * x47 + x57 + (-1) * x59 + x60 + (-1) * x61 + (-1) * x62 + x72 + x77 + x78 + (-1) * x79 + x90 + (-1) * x91 + (-1) * x94 + x95 + x106 + (-1) * x107 + (-1) * x109 + (-1) * x110 + x111 + x120 + (-1) * x121 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e231 + e163
  have e253 : (-1) * x49 + (-1) * x65 + x67 + x70 + (-1) * x71 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x80 + (-1) * x83 + x84 + (-1) * x86 + (-1) * x90 + x91 + x94 + (-1) * x95 + x108 + x125 = 0 := by linear_combination (-1) * e243 + (-1) * e163
  have e254 : x64 + (-1) * x68 + (-1) * x96 + x108 = 0 := by linear_combination h100 + (-1) * h96
  have e255 : (-1) * x101 + (-1) * x102 + x103 + x108 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination h117 + (-1) * h96
  have e256 : (-1) * x102 + x110 + (-1) * x116 + x118 + (-1) * x126 = 0 := by linear_combination e155 + (-1) * h96
  have e257 : (-1) * x36 + x38 + x44 + (-1) * x46 + (-1) * x68 + x70 + (-1) * x78 + (-1) * x102 + x110 = 0 := by linear_combination e160 + (-1) * h96
  have e258 : x36 + x40 + (-1) * x44 + (-1) * x64 + x68 + x72 + x96 = 0 := by linear_combination e162 + h96
  have e259 : x44 + x64 + (-1) * x68 + (-1) * x72 + (-1) * x80 + x84 = 0 := by linear_combination (-1) * e249 + h44
  have e260 : (-1) * x44 + (-1) * x125 = 0 := by linear_combination (-1) * e251 + (-1) * h44
  have e261 : (-1) * x44 + x49 + x65 + (-1) * x67 + (-1) * x70 + x71 + x72 + x77 + x78 + (-1) * x79 + x80 + x83 + (-1) * x84 + x86 + x90 + (-1) * x91 + (-1) * x94 + x95 + (-1) * x125 = 0 := by linear_combination (-1) * e253 + (-1) * h44
  have e262 : (-1) * x44 + (-1) * x64 + x68 + x96 = 0 := by linear_combination (-1) * e254 + (-1) * h44
  have e263 : (-1) * x44 + x101 + x102 + (-1) * x103 + x116 + (-1) * x117 + (-1) * x118 + x119 = 0 := by linear_combination (-1) * e255 + (-1) * h44
  have e264 : (-1) * x83 + (-1) * x90 + x91 + (-1) * x112 + x115 + x122 = 0 := by linear_combination (-1) * e190 + (-1) * h114
  have e265 : x33 + x34 + (-1) * x35 + x48 + (-1) * x49 + x51 + x96 + (-1) * x97 + (-1) * x98 + (-1) * x115 = 0 := by linear_combination (-1) * e208 + h114
  have e266 : (-1) * x115 + x120 + (-1) * x121 + (-1) * x122 = 0 := by linear_combination (-1) * e209 + h114
  have e267 : (-1) * x34 + x42 + x48 + x54 + x60 + (-1) * x62 + x116 + (-1) * x118 + x120 + (-1) * x122 + x126 = 0 := by linear_combination (-1) * e216 + h114
  have e268 : (-1) * x64 + x70 + (-1) * x86 + x98 + (-1) * x102 + (-1) * x112 + x118 = 0 := by linear_combination (-1) * e218 + (-1) * h114
  have e269 : x33 + x40 + (-1) * x41 + (-1) * x49 + x57 + x96 + (-1) * x97 + x120 + (-1) * x121 = 0 := by linear_combination (-1) * e211 + (-1) * h113
  have e270 : x48 + (-1) * x49 + (-1) * x80 = 0 := by linear_combination (-1) * e222 + h113
  have e271 : x53 + x68 + x80 + (-1) * x84 + x116 + (-1) * x117 = 0 := by linear_combination (-1) * e247 + (-1) * h113
  have e272 : x48 + x83 + x90 + (-1) * x91 + (-1) * x115 + (-1) * x122 = 0 := by linear_combination (-1) * e264 + h113
  have e273 : x48 + x64 + (-1) * x70 + x86 + (-1) * x98 + x102 + (-1) * x118 = 0 := by linear_combination (-1) * e268 + h113
  have e274 : x38 + (-1) * x39 + (-1) * x46 + x47 + (-1) * x53 + (-1) * x54 + x55 + (-1) * x60 + x61 + x62 = 0 := by linear_combination e182 + e167
  have e275 : (-1) * x37 + x38 + (-1) * x46 + (-1) * x68 + x70 + (-1) * x78 + (-1) * x102 + x110 = 0 := by linear_combination e257 + e167
  have e276 : x37 + x40 + (-1) * x64 + x68 + x72 + x96 = 0 := by linear_combination e258 + (-1) * e167
  have e277 : (-1) * x40 + x41 + (-1) * x72 + x91 + x121 = 0 := by linear_combination (-1) * e195 + e226
  have e278 : x41 + (-1) * x43 + x47 + (-1) * x75 + (-1) * x77 + x79 + x91 + x107 + x109 + (-1) * x111 + x121 = 0 := by linear_combination (-1) * e199 + e226
  have e279 : x65 + (-1) * x68 + x77 + (-1) * x91 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x121 = 0 := by linear_combination (-1) * e236 + (-1) * e226
  have e280 : x38 + x48 + x98 + (-1) * x102 = 0 := by linear_combination (-1) * h70 + (-1) * e149
  have e281 : x35 + x38 + (-1) * x39 + x42 + (-1) * x43 + (-1) * x46 + x47 + x48 + x98 + (-1) * x102 + x103 + (-1) * x106 + x107 + x110 + (-1) * x111 = 0 := by linear_combination (-1) * e47 + (-1) * e149
  have e282 : (-1) * x48 + x96 + (-1) * x98 = 0 := by linear_combination (-1) * e220 + e149
  have e283 : (-1) * x40 + x41 + (-1) * x43 + x44 + (-1) * x46 + x47 + (-1) * x48 + (-1) * x57 + x59 + (-1) * x60 + x61 + x62 + (-1) * x72 + (-1) * x77 + (-1) * x78 + x79 + (-1) * x90 + x91 + x94 + (-1) * x95 + (-1) * x106 + x107 + x109 + x110 + (-1) * x111 + (-1) * x120 + x121 + x122 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e252 + e149
  have e284 : (-1) * x33 + x35 + x49 + (-1) * x51 + (-1) * x96 + x97 + x98 + x115 = 0 := by linear_combination (-1) * e265 + (-1) * e149
  have e285 : (-1) * x42 + (-2) * x48 + (-1) * x54 + (-1) * x60 + x62 + (-1) * x116 + x118 + (-1) * x120 + x122 + (-1) * x126 = 0 := by linear_combination (-1) * e267 + e149
  have e286 : x68 + (-1) * x72 + (-1) * x80 = 0 := by linear_combination (-1) * e101 + e56
  have e287 : x68 + (-1) * x70 + x86 = 0 := by linear_combination (-1) * e219 + e56
  have e288 : (-1) * x44 + x72 + x80 + (-1) * x84 = 0 := by linear_combination (-1) * e259 + (-1) * e56
  have e289 : x44 + (-1) * x96 = 0 := by linear_combination (-1) * e262 + e56
  have e290 : (-1) * x48 + (-1) * x68 + x70 + (-1) * x86 + x98 + (-1) * x102 + x118 = 0 := by linear_combination (-1) * e273 + (-1) * e56
  have e291 : (-1) * x37 + (-1) * x40 + (-1) * x72 + (-1) * x96 = 0 := by linear_combination (-1) * e276 + e56
  have e292 : (-1) * x33 + (-1) * x40 + x41 + (-1) * x44 + x49 + (-1) * x57 + x97 + (-1) * x120 + x121 = 0 := by linear_combination (-1) * e269 + (-1) * e289
  have e293 : (-1) * x44 + x48 + x98 = 0 := by linear_combination (-1) * e282 + (-1) * e289
  have e294 : x33 + (-1) * x35 + x44 + (-1) * x49 + x51 + (-1) * x97 + (-1) * x98 + (-1) * x115 = 0 := by linear_combination (-1) * e284 + e289
  have e295 : x37 + x40 + x44 + x72 = 0 := by linear_combination (-1) * e291 + e289
  have e296 : x75 + (-1) * x91 + x95 + (-1) * x107 + (-1) * x127 = 0 := by linear_combination e184 + h78
  have e297 : (-1) * x42 + x43 + x46 + (-1) * x47 + x78 + x106 + (-1) * x107 + (-1) * x110 = 0 := by linear_combination e213 + h78
  have e298 : (-1) * x67 + (-1) * x68 + x71 + x75 + x83 + (-1) * x91 + x95 + (-1) * x111 = 0 := by linear_combination e244 + h78
  have e299 : (-1) * x44 + x49 + x65 + (-1) * x67 + (-1) * x70 + x71 + x72 + x77 + x78 + x80 + x83 + (-1) * x84 + x86 + x90 + (-1) * x91 + (-1) * x94 + x95 + (-1) * x111 + (-1) * x125 = 0 := by linear_combination e261 + h78
  have e300 : x41 + (-1) * x43 + x47 + (-1) * x75 + (-1) * x77 + x91 + x107 + x109 + x121 = 0 := by linear_combination e278 + (-1) * h78
  have e301 : (-1) * x40 + x41 + (-1) * x43 + x44 + (-1) * x46 + x47 + (-1) * x48 + (-1) * x57 + x59 + (-1) * x60 + x61 + x62 + (-1) * x72 + (-1) * x77 + (-1) * x78 + (-1) * x90 + x91 + x94 + (-1) * x95 + (-1) * x106 + x107 + x109 + x110 + (-1) * x120 + x121 + x122 + (-1) * x126 + x127 = 0 := by linear_combination e283 + (-1) * h78
  have e302 : (-1) * x102 + x119 = 0 := by linear_combination (-1) * h119 + (-1) * h103
  have e303 : (-1) * x33 + x35 + x37 + (-1) * x39 + x41 + (-1) * x43 + x47 + x97 + (-1) * x101 + x102 + x107 + x109 + (-1) * x111 = 0 := by linear_combination (-1) * e198 + h103
  have e304 : x68 + (-1) * x71 + (-1) * x101 + x102 = 0 := by linear_combination (-1) * e234 + h103
  have e305 : (-1) * x39 + x55 + x68 + (-1) * x71 + x102 + (-1) * x119 = 0 := by linear_combination (-1) * e245 + h103
  have e306 : x44 + (-1) * x101 + (-1) * x116 + x117 + x118 + (-1) * x119 = 0 := by linear_combination (-1) * e263 + h103
  have e307 : (-1) * x35 + (-1) * x38 + x39 + (-1) * x42 + x43 + x46 + (-1) * x47 + (-1) * x48 + (-1) * x98 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination (-1) * e281 + (-1) * h103
  have e308 : x44 + (-1) * x53 + x55 + x61 + x117 + (-1) * x119 + x127 = 0 := by linear_combination (-1) * e176 + (-1) * e260
  have e309 : x44 + x47 + x61 + x109 + (-1) * x111 + x127 = 0 := by linear_combination (-1) * e181 + (-1) * e260
  have e310 : (-1) * x41 + (-1) * x44 + x57 + (-1) * x61 + (-1) * x109 + (-1) * x121 = 0 := by linear_combination (-1) * e197 + e260
  have e311 : x44 + x107 + x109 + (-1) * x111 + x121 + x127 = 0 := by linear_combination (-1) * e200 + (-1) * e260
  have e312 : (-1) * x44 + (-1) * x49 + x53 + x57 + (-1) * x61 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination (-1) * e205 + e260
  have e313 : (-1) * x49 + (-1) * x65 + x67 + x70 + (-1) * x71 + (-1) * x72 + (-1) * x77 + (-1) * x78 + (-1) * x80 + (-1) * x83 + x84 + (-1) * x86 + (-1) * x90 + x91 + x94 + (-1) * x95 + x111 = 0 := by linear_combination (-1) * e299 + e260
  have e314 : x49 + x65 + x68 + (-1) * x70 + x72 + (-1) * x75 + x77 + x78 + x80 + (-1) * x84 + x86 + x90 + (-1) * x94 = 0 := by linear_combination (-1) * e313 + (-1) * e298
  have e315 : x39 + (-1) * x55 + (-1) * x101 + x119 = 0 := by linear_combination (-1) * e305 + e304
  have e316 : (-1) * x48 + x51 + (-1) * x55 + (-1) * x59 + (-1) * x68 + (-1) * x90 + x95 + x119 + x122 + (-1) * x127 = 0 := by linear_combination e246 + (-1) * e272
  have e317 : (-1) * x49 + x51 + x53 + (-1) * x55 + (-1) * x117 + x119 + (-1) * x120 + x121 + x122 = 0 := by linear_combination (-1) * e203 + (-1) * e266
  have e318 : (-1) * x33 + x35 + (-1) * x44 + x49 + (-1) * x51 + x97 + x98 + x120 + (-1) * x121 + (-1) * x122 = 0 := by linear_combination (-1) * e294 + e266
  have e319 : x68 + (-1) * x70 + (-1) * x84 + x118 = 0 := by linear_combination h87 + (-1) * h118
  have e320 : (-1) * x80 + x84 + (-1) * x118 = 0 := by linear_combination e114 + h118
  have e321 : (-1) * x38 + x46 + x54 + (-1) * x62 + (-1) * x70 + x78 + (-1) * x94 + x102 + (-1) * x110 + x126 = 0 := by linear_combination e130 + (-1) * h118
  have e322 : (-1) * x53 + (-1) * x54 + x55 + x84 + (-1) * x116 + x117 + (-1) * x119 = 0 := by linear_combination e239 + h118
  have e323 : x68 + (-1) * x70 + x118 = 0 := by linear_combination e287 + (-1) * h118
  have e324 : (-1) * x48 + (-1) * x68 + x70 + x98 + (-1) * x102 = 0 := by linear_combination e290 + h118
  have e325 : x49 + x65 + x68 + (-1) * x70 + x72 + (-1) * x75 + x77 + x78 + x80 + (-1) * x84 + x90 + (-1) * x94 + x118 = 0 := by linear_combination e314 + (-1) * h118
  have e326 : x38 + x70 + (-1) * x119 = 0 := by linear_combination (-1) * e61 + (-1) * e302
  have e327 : (-1) * x110 + x116 + (-1) * x118 + x119 + x126 = 0 := by linear_combination (-1) * e256 + e302
  have e328 : x37 + (-1) * x38 + x46 + x68 + (-1) * x70 + x78 + (-1) * x110 + x119 = 0 := by linear_combination (-1) * e275 + e302
  have e329 : (-1) * x38 + (-1) * x48 + (-1) * x98 + x119 = 0 := by linear_combination (-1) * e280 + e302
  have e330 : x33 + (-1) * x35 + (-1) * x37 + x39 + (-1) * x41 + x43 + (-1) * x47 + (-1) * x97 + x101 + (-1) * x107 + (-1) * x109 + x111 + (-1) * x119 = 0 := by linear_combination (-1) * e303 + (-1) * e302
  have e331 : x38 + (-1) * x46 + (-1) * x54 + x62 + x70 + (-1) * x78 + x94 + x110 + (-1) * x119 + (-1) * x126 = 0 := by linear_combination (-1) * e321 + (-1) * e302
  have e332 : x48 + x68 + (-1) * x70 + (-1) * x98 + x119 = 0 := by linear_combination (-1) * e324 + e302
  have e333 : (-1) * x44 + (-1) * x72 + x91 + x121 = 0 := by linear_combination e277 + e166
  have e334 : (-1) * x33 + (-2) * x44 + x49 + (-1) * x57 + x97 + (-1) * x120 + x121 = 0 := by linear_combination e292 + e166
  have e335 : x37 + x41 + (2) * x44 + x72 = 0 := by linear_combination e295 + (-1) * e166
  have e336 : (-1) * x43 + (-1) * x46 + x47 + (-1) * x48 + (-1) * x57 + x59 + (-1) * x60 + x61 + x62 + (-1) * x72 + (-1) * x77 + (-1) * x78 + (-1) * x90 + x91 + x94 + (-1) * x95 + (-1) * x106 + x107 + x109 + x110 + (-1) * x120 + x121 + x122 + (-1) * x126 + x127 = 0 := by linear_combination e301 + e166
  have e337 : (-1) * x44 + x46 + x61 + x78 + (-1) * x94 + (-1) * x110 + x126 = 0 := by linear_combination (-1) * e250 + e180
  have e338 : (-1) * x38 + x39 + x46 + (-1) * x47 + x53 + x54 + (-1) * x55 = 0 := by linear_combination (-1) * e274 + e180
  have e339 : x42 + (2) * x48 + x54 + x61 + x116 + (-1) * x118 + x120 + (-1) * x122 + x126 = 0 := by linear_combination (-1) * e285 + e180
  have e340 : x43 + x46 + (-1) * x47 + x48 + x57 + (-1) * x59 + x72 + x77 + x78 + x90 + (-1) * x91 + (-1) * x94 + x95 + x106 + (-1) * x107 + (-1) * x109 + (-1) * x110 + x120 + (-1) * x121 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e336 + e180
  have e341 : x46 + (-1) * x47 + (-1) * x54 + x55 + x118 + (-1) * x119 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e177 + e175
  have e342 : (-1) * x38 + x47 + x54 + (-1) * x70 + x78 + (-1) * x94 + (-1) * x110 + x119 + x126 = 0 := by linear_combination (-1) * e331 + (-1) * e175
  have e343 : x41 + (-1) * x43 + x47 + (-1) * x77 + x95 + x109 + x121 + (-1) * x127 = 0 := by linear_combination e300 + e296
  have e344 : x49 + x65 + x68 + (-1) * x70 + x72 + x77 + x78 + x80 + (-1) * x84 + x90 + (-1) * x91 + (-1) * x94 + x95 + (-1) * x107 + x118 + (-1) * x127 = 0 := by linear_combination e325 + e296
  have e345 : (-1) * x35 + (-1) * x38 + x39 + (-1) * x42 + x43 + (-1) * x44 + x46 + (-1) * x47 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination e307 + e293
  have e346 : (-1) * x33 + x35 + (-1) * x48 + x49 + (-1) * x51 + x97 + x120 + (-1) * x121 + (-1) * x122 = 0 := by linear_combination e318 + (-1) * e293
  have e347 : (-1) * x38 + (-1) * x44 + x119 = 0 := by linear_combination e329 + e293
  have e348 : (-1) * x44 + (2) * x48 + x68 + (-1) * x70 + x119 = 0 := by linear_combination e332 + e293
  have e349 : x78 + x106 + (-1) * x107 + (-1) * x110 = 0 := by linear_combination e297 + h47
  have e350 : x43 + x46 + (-1) * x47 + (2) * x48 + x54 + x61 + x116 + (-1) * x118 + x120 + (-1) * x122 + x126 = 0 := by linear_combination e339 + (-1) * h47
  have e351 : (-1) * x35 + (-1) * x38 + x39 + (-1) * x44 + x106 + (-1) * x107 + (-1) * x110 + x111 = 0 := by linear_combination e345 + h47
  have e352 : (-1) * x44 + x65 + (-1) * x68 + (-1) * x72 + x77 + (-1) * x97 + x101 + (-1) * x109 = 0 := by linear_combination e279 + e333
  have e353 : x43 + (-1) * x44 + x46 + (-1) * x47 + x48 + x57 + (-1) * x59 + x77 + x78 + x90 + (-1) * x94 + x95 + x106 + (-1) * x107 + (-1) * x109 + (-1) * x110 + x120 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination e340 + e333
  have e354 : (-1) * x44 + x49 + x65 + x68 + (-1) * x70 + x77 + x78 + x80 + (-1) * x84 + x90 + (-1) * x94 + x95 + (-1) * x107 + x118 + x121 + (-1) * x127 = 0 := by linear_combination e344 + e333
  have e355 : x44 + (-1) * x68 + x84 = 0 := by linear_combination (-1) * e288 + (-1) * e286
  have e356 : (-1) * x37 + (-1) * x41 + (-2) * x44 + (-1) * x68 + x80 = 0 := by linear_combination (-1) * e335 + (-1) * e286
  have e357 : x44 + (-1) * x65 + (2) * x68 + (-1) * x77 + (-1) * x80 + x97 + (-1) * x101 + x109 = 0 := by linear_combination (-1) * e352 + e286
  have e358 : (-1) * x78 + x111 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination e188 + (-1) * e349
  have e359 : (-1) * x35 + (-1) * x38 + x39 + (-1) * x44 + (-1) * x78 + x111 = 0 := by linear_combination e351 + (-1) * e349
  have e360 : x43 + (-1) * x44 + x46 + (-1) * x47 + x48 + x57 + (-1) * x59 + x77 + x90 + (-1) * x94 + x95 + (-1) * x109 + x120 + (-1) * x122 + x126 + (-1) * x127 = 0 := by linear_combination e353 + (-1) * e349
  have e361 : (-1) * x43 + x44 + (-1) * x46 + x47 + (-2) * x48 + x51 + (-1) * x55 + (-1) * x57 + (-1) * x68 + (-1) * x77 + (-2) * x90 + x94 + x109 + x119 + (-1) * x120 + (2) * x122 + (-1) * x126 = 0 := by linear_combination (-1) * e360 + e316
  have e362 : (-1) * x41 + x43 + (-1) * x44 + (-1) * x47 + x49 + x65 + x68 + (-1) * x70 + (2) * x77 + x78 + x80 + (-1) * x84 + x90 + (-1) * x94 + (-1) * x107 + (-1) * x109 + x118 = 0 := by linear_combination e354 + (-1) * e343
  have e363 : x35 + x37 + (-1) * x39 + x48 + (-1) * x51 + (-1) * x53 + x55 = 0 := by linear_combination (-1) * h36 + (-1) * e147
  have e364 : x37 + x41 + x48 + (-1) * x53 + (-1) * x57 + x61 = 0 := by linear_combination (-1) * e169 + (-1) * e147
  have e365 : x35 + x37 + (-1) * x39 + x41 + (-1) * x43 + x47 + x48 + (-1) * x49 + x97 + (-1) * x101 + x107 + x109 + (-1) * x111 + x119 = 0 := by linear_combination (-1) * e330 + (-1) * e147
  have e366 : (2) * x44 + (-1) * x48 + x57 + (-1) * x97 + x120 + (-1) * x121 = 0 := by linear_combination (-1) * e334 + e147
  have e367 : (-1) * x35 + x51 + (-1) * x97 + (-1) * x120 + x121 + x122 = 0 := by linear_combination (-1) * e346 + e147
  have e368 : x37 + x46 + x68 + x78 + (-1) * x110 = 0 := by linear_combination e328 + e326
  have e369 : x39 + x46 + (-1) * x47 + x53 + x54 + (-1) * x55 + x70 + (-1) * x119 = 0 := by linear_combination e338 + e326
  have e370 : x47 + x54 + x78 + (-1) * x94 + (-1) * x110 + x126 = 0 := by linear_combination e342 + e326
  have e371 : (-1) * x44 + x70 = 0 := by linear_combination e347 + e326
  have e372 : (-1) * x35 + x39 + (-1) * x44 + x70 + (-1) * x78 + x111 + (-1) * x119 = 0 := by linear_combination e359 + e326
  have e373 : (-1) * x44 + x68 + (-1) * x84 + x118 = 0 := by linear_combination e319 + e371
  have e374 : (-1) * x44 + x68 + x118 = 0 := by linear_combination e323 + e371
  have e375 : (-2) * x44 + (2) * x48 + x68 + x119 = 0 := by linear_combination e348 + e371
  have e376 : (-1) * x41 + x43 + (-2) * x44 + (-1) * x47 + x49 + x65 + x68 + (2) * x77 + x78 + x80 + (-1) * x84 + x90 + (-1) * x94 + (-1) * x107 + (-1) * x109 + x118 = 0 := by linear_combination e362 + e371
  have e377 : x39 + x44 + x46 + (-1) * x47 + x53 + x54 + (-1) * x55 + (-1) * x119 = 0 := by linear_combination e369 + (-1) * e371
  have e378 : (-1) * x35 + x39 + (-1) * x78 + x111 + (-1) * x119 = 0 := by linear_combination e372 + (-1) * e371
  have e379 : x41 + x44 + x48 + (-1) * x49 + x61 + x109 + x121 = 0 := by linear_combination (-1) * e310 + (-1) * e99
  have e380 : x44 + x48 + (-1) * x53 + x61 + x117 + x121 = 0 := by linear_combination (-1) * e312 + (-1) * e99
  have e381 : x43 + (-1) * x44 + x46 + (-1) * x47 + x48 + x49 + (-1) * x51 + x55 + x68 + x77 + (2) * x90 + (-1) * x94 + (-1) * x109 + (-1) * x119 + x120 + (-2) * x122 + x126 = 0 := by linear_combination (-1) * e361 + e99
  have e382 : (-1) * x37 + (-1) * x41 + (-2) * x48 + x49 + x53 + (-1) * x61 = 0 := by linear_combination (-1) * e364 + e99
  have e383 : (-2) * x44 + (2) * x48 + (-1) * x49 + x97 + (-1) * x120 + x121 = 0 := by linear_combination (-1) * e366 + (-1) * e99
  have e384 : (-1) * x48 + x49 + (-1) * x53 + (-1) * x68 + x84 + (-1) * x116 + x117 = 0 := by linear_combination (-1) * e271 + (-1) * e270
  have e385 : x48 + (-1) * x49 + (-1) * x84 + x118 = 0 := by linear_combination (-1) * e320 + e270
  have e386 : x37 + x41 + (2) * x44 + (-1) * x48 + x49 + x68 = 0 := by linear_combination (-1) * e356 + (-1) * e270
  have e387 : (-1) * x44 + x48 + (-1) * x49 + x65 + (-2) * x68 + x77 + (-1) * x97 + x101 + (-1) * x109 = 0 := by linear_combination (-1) * e357 + e270
  have e388 : x41 + (-1) * x43 + (2) * x44 + x47 + (-1) * x48 + (-1) * x65 + (-1) * x68 + (-2) * x77 + (-1) * x78 + x84 + (-1) * x90 + x94 + x107 + x109 + (-1) * x118 = 0 := by linear_combination (-1) * e376 + (-1) * e270
  have e389 : (-1) * x44 + (-1) * x53 + (-1) * x54 + x55 + x68 + (-1) * x116 + x117 + (-1) * x119 = 0 := by linear_combination e322 + (-1) * e355
  have e390 : x118 = 0 := by linear_combination e373 + e355
  have e391 : (-1) * x44 + (-1) * x48 + x49 + (-1) * x53 + (-1) * x116 + x117 = 0 := by linear_combination e384 + (-1) * e355
  have e392 : x44 + x48 + (-1) * x49 + (-1) * x68 + x118 = 0 := by linear_combination e385 + e355
  have e393 : x41 + (-1) * x43 + x44 + x47 + (-1) * x48 + (-1) * x65 + (-2) * x77 + (-1) * x78 + (-1) * x90 + x94 + x107 + x109 + (-1) * x118 = 0 := by linear_combination e388 + (-1) * e355
  have e394 : x54 + (-1) * x55 + x119 = 0 := by linear_combination h53 + e390
  have e395 : x44 + (-1) * x101 + (-1) * x116 + x117 + (-1) * x119 = 0 := by linear_combination e306 + (-1) * e390
  have e396 : (-1) * x110 + x116 + x119 + x126 = 0 := by linear_combination e327 + e390
  have e397 : x46 + (-1) * x47 + (-1) * x54 + x55 + (-1) * x119 + (-1) * x126 + x127 = 0 := by linear_combination e341 + (-1) * e390
  have e398 : x43 + x46 + (-1) * x47 + (2) * x48 + x54 + x61 + x116 + x120 + (-1) * x122 + x126 = 0 := by linear_combination e350 + e390
  have e399 : (-1) * x44 + x68 = 0 := by linear_combination e374 + (-1) * e390
  have e400 : x44 + x48 + (-1) * x49 + (-1) * x68 = 0 := by linear_combination e392 + (-1) * e390
  have e401 : x41 + (-1) * x43 + x44 + x47 + (-1) * x48 + (-1) * x65 + (-2) * x77 + (-1) * x78 + (-1) * x90 + x94 + x107 + x109 = 0 := by linear_combination e393 + e390
  have e402 : x37 + x44 + x46 + x78 + (-1) * x110 = 0 := by linear_combination e368 + (-1) * e399
  have e403 : (-1) * x44 + (2) * x48 + x119 = 0 := by linear_combination e375 + (-1) * e399
  have e404 : x43 + x46 + (-1) * x47 + x48 + x49 + (-1) * x51 + x55 + x77 + (2) * x90 + (-1) * x94 + (-1) * x109 + (-1) * x119 + x120 + (-2) * x122 + x126 = 0 := by linear_combination e381 + (-1) * e399
  have e405 : x37 + x41 + (3) * x44 + (-1) * x48 + x49 = 0 := by linear_combination e386 + (-1) * e399
  have e406 : (-3) * x44 + x48 + (-1) * x49 + x65 + x77 + (-1) * x97 + x101 + (-1) * x109 = 0 := by linear_combination e387 + (2) * e399
  have e407 : (-1) * x53 + (-1) * x54 + x55 + (-1) * x116 + x117 + (-1) * x119 = 0 := by linear_combination e389 + (-1) * e399
  have e408 : x48 + (-1) * x49 = 0 := by linear_combination e400 + e399
  have e409 : x44 + (-1) * x46 + (-1) * x61 + (-1) * x78 + x94 + x116 + x119 = 0 := by linear_combination (-1) * e337 + e396
  have e410 : (-1) * x47 + (-1) * x54 + (-1) * x78 + x94 + x116 + x119 = 0 := by linear_combination (-1) * e370 + e396
  have e411 : (-1) * x37 + (-1) * x44 + (-1) * x46 + (-1) * x78 + x116 + x119 + x126 = 0 := by linear_combination (-1) * e402 + e396
  have e412 : x39 + x44 + x46 + (-1) * x47 + x53 + (-2) * x119 = 0 := by linear_combination e377 + (-1) * e394
  have e413 : x46 + (-1) * x47 + (-1) * x126 + x127 = 0 := by linear_combination e397 + e394
  have e414 : x43 + x46 + (-1) * x47 + (2) * x48 + x55 + x61 + x116 + (-1) * x119 + x120 + (-1) * x122 + x126 = 0 := by linear_combination e398 + (-1) * e394
  have e415 : (-1) * x53 + (-1) * x116 + x117 = 0 := by linear_combination e407 + e394
  have e416 : (-1) * x47 + (-1) * x55 + (-1) * x78 + x94 + x116 + (2) * x119 = 0 := by linear_combination e410 + e394
  have e417 : x35 + x37 + (-1) * x39 + x41 + (-1) * x43 + (-1) * x44 + x47 + x48 + (-1) * x49 + x97 + (-1) * x101 + x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination e365 + (-1) * e311
  have e418 : x41 + (-1) * x43 + x47 + (-1) * x48 + (-1) * x65 + (-2) * x77 + (-1) * x78 + (-1) * x90 + x94 + x111 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination e401 + (-1) * e311
  have e419 : (-1) * x49 + x51 + x53 + (-1) * x55 + (-1) * x117 + x119 + x121 + x126 = 0 := by linear_combination e317 + e153
  have e420 : (-1) * x35 + x51 + (-1) * x97 + x121 + x126 = 0 := by linear_combination e367 + e153
  have e421 : (-2) * x44 + (2) * x48 + (-1) * x49 + x97 + x121 + (-1) * x122 + x126 = 0 := by linear_combination e383 + e153
  have e422 : x43 + x46 + (-1) * x47 + x48 + x49 + (-1) * x51 + x55 + x77 + (2) * x90 + (-1) * x94 + (-1) * x109 + (-1) * x119 + (-1) * x122 = 0 := by linear_combination e404 + (-1) * e153
  have e423 : x43 + x46 + (-1) * x47 + (2) * x48 + x55 + x61 + x116 + (-1) * x119 = 0 := by linear_combination e414 + (-1) * e153
  have e424 : (2) * x44 + (-2) * x48 + x49 + (-1) * x78 + (-1) * x97 + x111 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e421 + e358
  have e425 : (-1) * x43 + (-1) * x46 + x47 + (-1) * x48 + (-1) * x49 + x51 + (-1) * x55 + (-1) * x77 + (-1) * x78 + (-2) * x90 + x94 + x109 + x111 + x119 + x126 + (-1) * x127 = 0 := by linear_combination (-1) * e422 + e358
  have e426 : x48 + x65 + x77 + (-1) * x97 + x101 + (-1) * x109 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination (-1) * e248 + e408
  have e427 : (-1) * x41 + (-1) * x44 + (-1) * x61 + (-1) * x109 + (-1) * x121 = 0 := by linear_combination (-1) * e379 + e408
  have e428 : x37 + x41 + x48 + (-1) * x53 + x61 = 0 := by linear_combination (-1) * e382 + (-1) * e408
  have e429 : x44 + x53 + x116 + (-1) * x117 = 0 := by linear_combination (-1) * e391 + (-1) * e408
  have e430 : (-1) * x37 + (-1) * x41 + (-3) * x44 = 0 := by linear_combination (-1) * e405 + (-1) * e408
  have e431 : (3) * x44 + (-1) * x65 + (-1) * x77 + x97 + (-1) * x101 + x109 = 0 := by linear_combination (-1) * e406 + e408
  have e432 : (-1) * x35 + (-1) * x37 + x39 + (-1) * x41 + x43 + x44 + (-1) * x47 + (-1) * x97 + x101 + (-1) * x119 + x121 + x127 = 0 := by linear_combination (-1) * e417 + e408
  have e433 : x48 + (-1) * x51 + (-1) * x53 + x55 + x117 + (-1) * x119 + (-1) * x121 + (-1) * x126 = 0 := by linear_combination (-1) * e419 + e408
  have e434 : (-2) * x44 + x48 + x78 + x97 + (-1) * x111 + x121 + x127 = 0 := by linear_combination (-1) * e424 + (-1) * e408
  have e435 : x43 + x46 + (-1) * x47 + (2) * x48 + (-1) * x51 + x55 + x77 + x78 + (2) * x90 + (-1) * x94 + (-1) * x109 + (-1) * x111 + (-1) * x119 + (-1) * x126 + x127 = 0 := by linear_combination (-1) * e425 + e408
  have e436 : (-1) * x35 + x39 + x41 + (3) * x44 + (-1) * x48 + x51 + x53 + (-1) * x55 = 0 := by linear_combination (-1) * e363 + (-1) * e430
  have e437 : (-1) * x41 + (-2) * x44 + x46 + x78 + (-1) * x116 + (-1) * x119 + (-1) * x126 = 0 := by linear_combination (-1) * e411 + e430
  have e438 : (3) * x44 + (-1) * x48 + x53 + (-1) * x61 = 0 := by linear_combination (-1) * e428 + (-1) * e430
  have e439 : x35 + (-1) * x39 + (-1) * x43 + (-4) * x44 + x47 + x97 + (-1) * x101 + x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e432 + e430
  have e440 : (-1) * x41 + x43 + (3) * x44 + (-1) * x47 + x48 + x77 + x78 + x90 + (-1) * x94 + x97 + (-1) * x101 + x109 + (-1) * x111 + x121 + x127 = 0 := by linear_combination (-1) * e418 + e431
  have e441 : (-3) * x44 + (-1) * x48 + x117 + x121 = 0 := by linear_combination (-1) * e426 + (-1) * e431
  have e442 : x39 + (-1) * x44 + (-1) * x55 + x116 + (-1) * x117 + (2) * x119 = 0 := by linear_combination (-1) * e395 + e315
  have e443 : (-1) * x35 + (2) * x39 + x43 + (4) * x44 + (-1) * x47 + (-1) * x55 + (-1) * x97 + x121 + x127 = 0 := by linear_combination (-1) * e439 + e315
  have e444 : x39 + x41 + (-1) * x43 + (-3) * x44 + x47 + (-1) * x48 + (-1) * x55 + (-1) * x77 + (-1) * x78 + (-1) * x90 + x94 + (-1) * x97 + (-1) * x109 + x111 + x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e440 + e315
  have e445 : x39 + (-1) * x51 + (-1) * x78 + x97 + x111 + (-1) * x119 + (-1) * x121 + (-1) * x126 = 0 := by linear_combination (-1) * e420 + e378
  have e446 : (-1) * x41 + (-3) * x44 + x48 + (-1) * x51 + (-1) * x53 + x55 + (-1) * x78 + x111 + (-1) * x119 = 0 := by linear_combination (-1) * e436 + e378
  have e447 : (-1) * x39 + (-1) * x43 + (-4) * x44 + x47 + x55 + (-1) * x78 + x97 + x111 + (-1) * x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e443 + e378
  have e448 : x44 + (-1) * x46 + (-1) * x61 + (-1) * x78 + (-1) * x109 + x116 + x119 + (-1) * x121 + x126 = 0 := by linear_combination (-1) * e437 + e427
  have e449 : (-1) * x39 + x43 + (4) * x44 + (-1) * x47 + x48 + x55 + x61 + x77 + x78 + x90 + (-1) * x94 + x97 + (2) * x109 + (-1) * x111 + (-1) * x119 + (2) * x121 + x127 = 0 := by linear_combination (-1) * e444 + (-1) * e427
  have e450 : (2) * x44 + (-1) * x48 + x51 + x53 + (-1) * x55 + (-1) * x61 + x78 + (-1) * x109 + (-1) * x111 + x119 + (-1) * x121 = 0 := by linear_combination (-1) * e446 + e427
  have e451 : x46 + (-1) * x47 + (-1) * x48 + x51 + x53 + (-1) * x55 + (-1) * x117 + x119 + x121 + x127 = 0 := by linear_combination (-1) * e433 + e413
  have e452 : (-1) * x43 + (-2) * x48 + x51 + (-1) * x55 + (-1) * x77 + (-1) * x78 + (-2) * x90 + x94 + x109 + x111 + x119 = 0 := by linear_combination (-1) * e435 + e413
  have e453 : (-1) * x39 + x46 + (-1) * x47 + x51 + x78 + (-1) * x97 + (-1) * x111 + x119 + x121 + x127 = 0 := by linear_combination (-1) * e445 + e413
  have e454 : (-1) * x44 + x47 + x61 + x78 + x109 + (-1) * x116 + (-1) * x119 + x121 + (-1) * x127 = 0 := by linear_combination (-1) * e448 + (-1) * e413
  have e455 : x39 + (-4) * x44 + x47 + x48 + (-1) * x51 + (-1) * x61 + x90 + (-1) * x97 + (-3) * x109 + (-2) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e449 + (-1) * e452
  have e456 : x44 + (-1) * x46 + x47 + x55 + (-1) * x61 + (-1) * x119 = 0 := by linear_combination e409 + (-1) * e416
  have e457 : (-1) * x39 + (-4) * x44 + x46 + (2) * x48 + (2) * x55 + x61 + (-1) * x78 + x97 + x111 + x116 + (-2) * x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination e447 + e423
  have e458 : (-1) * x44 = 0 := by linear_combination (-1) * e429 + (-1) * e415
  have e459 : (-1) * x39 + x44 + x53 + x55 + (-2) * x119 = 0 := by linear_combination (-1) * e442 + (-1) * e415
  have e460 : x44 + (-1) * x47 + (-1) * x53 + (-1) * x61 + (-1) * x78 + (-1) * x109 + x117 + x119 + (-1) * x121 + x127 = 0 := by linear_combination (-1) * e454 + e415
  have e461 : x39 + (4) * x44 + (-1) * x46 + (-2) * x48 + x53 + (-2) * x55 + (-1) * x61 + x78 + (-1) * x97 + (-1) * x111 + (-1) * x117 + (2) * x119 + x121 + x127 = 0 := by linear_combination (-1) * e457 + (-1) * e415
  have e462 : x53 + (-1) * x55 + (-1) * x61 + (-1) * x117 + x119 + (-1) * x127 = 0 := by linear_combination (-1) * e308 + (-1) * e458
  have e463 : (-1) * x47 + (-1) * x61 + (-1) * x109 + x111 + (-1) * x127 = 0 := by linear_combination (-1) * e309 + (-1) * e458
  have e464 : (-1) * x48 + x53 + (-1) * x61 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination (-1) * e380 + (-1) * e458
  have e465 : (-2) * x48 + (-1) * x119 = 0 := by linear_combination (-1) * e403 + e458
  have e466 : (-1) * x39 + (-1) * x46 + x47 + (-1) * x53 + (2) * x119 = 0 := by linear_combination (-1) * e412 + (-1) * e458
  have e467 : (-1) * x48 + (-1) * x78 + (-1) * x97 + x111 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e434 + (2) * e458
  have e468 : x48 + (-1) * x53 + x61 = 0 := by linear_combination (-1) * e438 + (-3) * e458
  have e469 : x48 + (-1) * x117 + (-1) * x121 = 0 := by linear_combination (-1) * e441 + (3) * e458
  have e470 : x48 + (-1) * x51 + (-1) * x53 + x55 + x61 + (-1) * x78 + x109 + x111 + (-1) * x119 + x121 = 0 := by linear_combination (-1) * e450 + (-2) * e458
  have e471 : x46 + (-1) * x47 + (-1) * x55 + x61 + x119 = 0 := by linear_combination (-1) * e456 + (-1) * e458
  have e472 : x39 + (-1) * x53 + (-1) * x55 + (2) * x119 = 0 := by linear_combination (-1) * e459 + (-1) * e458
  have e473 : x47 + x53 + x61 + x78 + x109 + (-1) * x117 + (-1) * x119 + x121 + (-1) * x127 = 0 := by linear_combination (-1) * e460 + (-1) * e458
  have e474 : (-1) * x39 + x46 + (2) * x48 + (-1) * x53 + (2) * x55 + x61 + (-1) * x78 + x97 + x111 + x117 + (-2) * x119 + (-1) * x121 + (-1) * x127 = 0 := by linear_combination (-1) * e461 + (-4) * e458
  have e475 : (-2) * x46 + (2) * x47 + (-2) * x51 + (-2) * x53 + (2) * x55 + (2) * x117 + (-3) * x119 + (-2) * x121 + (-2) * x127 = 0 := by linear_combination (-2) * e451 + e465
  have e476 : (-2) * x53 + (2) * x61 + (2) * x117 + (-1) * x119 + (2) * x121 = 0 := by linear_combination (-2) * e464 + e465
  have e477 : (2) * x78 + (2) * x97 + (-2) * x111 + (-1) * x119 + (2) * x121 + (2) * x127 = 0 := by linear_combination (-2) * e467 + e465
  have e478 : (2) * x53 + (-2) * x61 + x119 = 0 := by linear_combination (-2) * e468 + (-1) * e465
  have e479 : (2) * x117 + x119 + (2) * x121 = 0 := by linear_combination (-2) * e469 + (-1) * e465
  have e480 : (2) * x51 + (2) * x53 + (-2) * x55 + (-2) * x61 + (2) * x78 + (-2) * x109 + (-2) * x111 + (3) * x119 + (-2) * x121 = 0 := by linear_combination (-2) * e470 + (-1) * e465
  have e481 : x39 + (-1) * x46 + x53 + (-2) * x55 + (-1) * x61 + x78 + (-1) * x97 + (-1) * x111 + (-1) * x117 + (3) * x119 + x121 + x127 = 0 := by linear_combination (-1) * e474 + (-1) * e465
  have e482 : (-1) * x53 + (-1) * x78 + (-1) * x111 + x117 + x119 + (-1) * x121 + (2) * x127 = 0 := by linear_combination (-1) * e473 + (-1) * e463
  have e483 : (-2) * x47 + (-2) * x51 + (-2) * x53 + (2) * x55 + (-2) * x78 + (4) * x111 + (-3) * x119 + (2) * x121 + (-2) * x127 = 0 := by linear_combination (-1) * e480 + (2) * e463
  have e484 : x46 + (-1) * x47 + x51 + (-1) * x53 + (-1) * x55 + x78 + (-1) * x97 + (-1) * x111 + (3) * x119 + x121 + x127 = 0 := by linear_combination e453 + e472
  have e485 : (-1) * x46 + x47 + (-2) * x53 + (-1) * x55 + (4) * x119 = 0 := by linear_combination e466 + e472
  have e486 : (-1) * x46 + (2) * x53 + (-1) * x55 + (-1) * x61 + x78 + (-1) * x97 + (-1) * x111 + (-1) * x117 + x119 + x121 + x127 = 0 := by linear_combination e481 + (-1) * e472
  have e487 : (-1) * x117 + x119 + (-1) * x127 = 0 := by linear_combination e462 + e179
  have e488 : x46 + (-1) * x47 + x53 + (-2) * x55 + x119 = 0 := by linear_combination e471 + (-1) * e179
  have e489 : (-2) * x55 + (2) * x117 + (-1) * x119 + (2) * x121 = 0 := by linear_combination e476 + (-2) * e179
  have e490 : (2) * x55 + x119 = 0 := by linear_combination e478 + (2) * e179
  have e491 : (-1) * x46 + x53 + x78 + (-1) * x97 + (-1) * x111 + (-1) * x117 + x119 + x121 + x127 = 0 := by linear_combination e486 + e179
  have e492 : (-2) * x46 + (2) * x47 + (-2) * x51 + (-2) * x53 + (2) * x117 + (-4) * x119 + (-2) * x121 + (-2) * x127 = 0 := by linear_combination e475 + (-1) * e490
  have e493 : (-2) * x47 + (-2) * x51 + (-2) * x53 + (-2) * x78 + (4) * x111 + (-4) * x119 + (2) * x121 + (-2) * x127 = 0 := by linear_combination e483 + (-1) * e490
  have e494 : (2) * x46 + (-2) * x47 + (2) * x51 + (-2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (7) * x119 + (2) * x121 + (2) * x127 = 0 := by linear_combination (2) * e484 + e490
  have e495 : (-2) * x46 + (2) * x47 + (-4) * x53 + (9) * x119 = 0 := by linear_combination (2) * e485 + e490
  have e496 : x46 + (-1) * x47 + x53 + (2) * x119 = 0 := by linear_combination e488 + e490
  have e497 : (2) * x117 + (2) * x121 = 0 := by linear_combination e489 + e490
  have e498 : x119 = 0 := by linear_combination e479 + (-1) * e497
  have e499 : (-2) * x53 + (-2) * x78 + (-2) * x111 + (2) * x119 + (-4) * x121 + (4) * x127 = 0 := by linear_combination (2) * e482 + (-1) * e497
  have e500 : (2) * x119 + (2) * x121 + (-2) * x127 = 0 := by linear_combination (2) * e487 + e497
  have e501 : (-2) * x46 + (2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (2) * x119 + (4) * x121 + (2) * x127 = 0 := by linear_combination (2) * e491 + e497
  have e502 : (-2) * x46 + (2) * x47 + (-2) * x51 + (-2) * x53 + (-4) * x119 + (-4) * x121 + (-2) * x127 = 0 := by linear_combination e492 + (-1) * e497
  have e503 : (2) * x78 + (2) * x97 + (-2) * x111 + (2) * x121 + (2) * x127 = 0 := by linear_combination e477 + e498
  have e504 : (-2) * x47 + (-2) * x51 + (-2) * x53 + (-2) * x78 + (4) * x111 + (2) * x121 + (-2) * x127 = 0 := by linear_combination e493 + (4) * e498
  have e505 : (2) * x46 + (-2) * x47 + (2) * x51 + (-2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (2) * x121 + (2) * x127 = 0 := by linear_combination e494 + (-7) * e498
  have e506 : (-2) * x46 + (2) * x47 + (-4) * x53 = 0 := by linear_combination e495 + (-9) * e498
  have e507 : x46 + (-1) * x47 + x53 = 0 := by linear_combination e496 + (-2) * e498
  have e508 : (-2) * x53 + (-2) * x78 + (-2) * x111 + (-4) * x121 + (4) * x127 = 0 := by linear_combination e499 + (-2) * e498
  have e509 : (2) * x121 + (-2) * x127 = 0 := by linear_combination e500 + (-2) * e498
  have e510 : (-2) * x46 + (2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (4) * x121 + (2) * x127 = 0 := by linear_combination e501 + (-2) * e498
  have e511 : (-2) * x46 + (2) * x47 + (-2) * x51 + (-2) * x53 + (-4) * x121 + (-2) * x127 = 0 := by linear_combination e502 + (4) * e498
  have e512 : (2) * x78 + (2) * x97 + (-2) * x111 + (4) * x127 = 0 := by linear_combination e503 + (-1) * e509
  have e513 : (-2) * x47 + (-2) * x51 + (-2) * x53 + (-2) * x78 + (4) * x111 = 0 := by linear_combination e504 + (-1) * e509
  have e514 : (2) * x46 + (-2) * x47 + (2) * x51 + (-2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (4) * x127 = 0 := by linear_combination e505 + (-1) * e509
  have e515 : (-2) * x53 + (-2) * x78 + (-2) * x111 = 0 := by linear_combination e508 + (2) * e509
  have e516 : (-2) * x46 + (2) * x53 + (2) * x78 + (-2) * x97 + (-2) * x111 + (6) * x127 = 0 := by linear_combination e510 + (-2) * e509
  have e517 : (-2) * x46 + (2) * x47 + (-2) * x51 + (-2) * x53 + (-6) * x127 = 0 := by linear_combination e511 + (2) * e509
  have e518 : (2) * x46 + (-2) * x47 + (2) * x51 + (-2) * x53 + (4) * x78 + (-4) * x111 + (8) * x127 = 0 := by linear_combination e514 + e512
  have e519 : (-2) * x46 + (2) * x53 + (4) * x78 + (-4) * x111 + (10) * x127 = 0 := by linear_combination e516 + e512
  have e520 : (2) * x47 + (2) * x51 + (-6) * x111 = 0 := by linear_combination (-1) * e513 + e515
  have e521 : (-2) * x46 + (2) * x47 + (-2) * x51 + (6) * x53 + (8) * x111 + (-8) * x127 = 0 := by linear_combination (-1) * e518 + (-2) * e515
  have e522 : (2) * x46 + (2) * x53 + (8) * x111 + (-10) * x127 = 0 := by linear_combination (-1) * e519 + (-2) * e515
  have e523 : (-2) * x46 + (4) * x47 + (-2) * x53 + (-6) * x111 + (-6) * x127 = 0 := by linear_combination e517 + e520
  have e524 : (-2) * x46 + (4) * x47 + (6) * x53 + (2) * x111 + (-8) * x127 = 0 := by linear_combination e521 + e520
  have e525 : (2) * x53 = 0 := by linear_combination (-1) * e506 + (-2) * e507
  have e526 : (-2) * x46 + (-2) * x53 + (6) * x111 + (6) * x127 = 0 := by linear_combination (-1) * e523 + (-4) * e507
  have e527 : (-2) * x46 + (-10) * x53 + (-2) * x111 + (8) * x127 = 0 := by linear_combination (-1) * e524 + (-4) * e507
  have e528 : (2) * x46 + (8) * x111 + (-10) * x127 = 0 := by linear_combination e522 + (-1) * e525
  have e529 : (-2) * x46 + (6) * x111 + (6) * x127 = 0 := by linear_combination e526 + e525
  have e530 : (-2) * x46 + (-2) * x111 + (8) * x127 = 0 := by linear_combination e527 + (5) * e525
  have e531 : (14) * x111 + (-4) * x127 = 0 := by linear_combination e529 + e528
  have e532 : (6) * x111 + (-2) * x127 = 0 := by linear_combination e530 + e528
  have e533 : (-2) * x111 = 0 := by linear_combination (-1) * e531 + (2) * e532
  have z111 : x111 = 0 := by
    have z : (-2) * x111 = 0 := by linear_combination e533
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z127 : x127 = 0 := by
    have z : (-2) * x127 = 0 := by linear_combination e532 + (-6) * z111
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z46 : x46 = 0 := by
    have z : (2) * x46 = 0 := by linear_combination e528 + (-8) * z111 + (10) * z127
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z53 : x53 = 0 := by
    have z : (2) * x53 = 0 := by linear_combination e525
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z47 : x47 = 0 := by linear_combination (-1) * e507 + z53 + z46
  have z51 : x51 = 0 := by
    have z : (2) * x51 = 0 := by linear_combination e520 + (6) * z111 + (-2) * z47
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z78 : x78 = 0 := by
    have z : (-2) * x78 = 0 := by linear_combination e515 + (2) * z53 + (2) * z111
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z97 : x97 = 0 := by
    have z : (2) * x97 = 0 := by linear_combination e512 + (2) * z111 + (-2) * z78 + (-4) * z127
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z121 : x121 = 0 := by
    have z : (2) * x121 = 0 := by linear_combination e509 + (2) * z127
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z119 : x119 = 0 := e498
  have z117 : x117 = 0 := by
    have z : (2) * x117 = 0 := by linear_combination e497 + (-2) * z121
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z55 : x55 = 0 := by
    have z : (2) * x55 = 0 := by linear_combination e490 + (-1) * z119
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z61 : x61 = 0 := by linear_combination e179 + z53 + (-1) * z55
  have z39 : x39 = 0 := by linear_combination e472 + z53 + z55 + (-2) * z119
  have z109 : x109 = 0 := by linear_combination (-1) * e463 + (-1) * z127 + (-1) * z47 + (-1) * z61 + z111
  have z48 : x48 = 0 := by
    have z : (-2) * x48 = 0 := by linear_combination e465 + z119
    exact (mul_eq_zero.mp z).resolve_left (by norm_num)
  have z44 : x44 = 0 := by linear_combination (-1) * e458
  have z116 : x116 = 0 := by linear_combination (-1) * e415 + z117 + (-1) * z53
  have z43 : x43 = 0 := by linear_combination e423 + (-1) * z46 + z47 + (-2) * z48 + (-1) * z116 + (-1) * z55 + z119 + (-1) * z61
  have z94 : x94 = 0 := by linear_combination e416 + z78 + z47 + (-1) * z116 + z55 + (-2) * z119
  have z90 : x90 = 0 := by linear_combination e455 + z97 + (-1) * z39 + (4) * z44 + (3) * z109 + (-1) * z48 + (-1) * z47 + z51 + (2) * z121 + z61 + z127
  have z77 : x77 = 0 := by linear_combination (-1) * e452 + (-1) * z78 + z119 + (-2) * z90 + z94 + (-1) * z43 + z109 + z111 + (-2) * z48 + z51 + (-1) * z55
  have z126 : x126 = 0 := by linear_combination (-1) * e413 + z46 + (-1) * z47 + z127
  have z41 : x41 = 0 := by linear_combination (-1) * e427 + (-1) * z44 + (-1) * z109 + (-1) * z121 + (-1) * z61
  have z35 : x35 = 0 := by linear_combination (-1) * e378 + z39 + (-1) * z78 + z111 + (-1) * z119
  have z101 : x101 = 0 := by linear_combination (-1) * e315 + z39 + z119 + (-1) * z55
  have z65 : x65 = 0 := by linear_combination (-1) * e431 + z97 + (-1) * z101 + (3) * z44 + (-1) * z77 + z109
  have z37 : x37 = 0 := by linear_combination (-1) * e430 + (-1) * z41 + (-3) * z44
  have z49 : x49 = 0 := by linear_combination (-1) * e408 + z48
  have z122 : x122 = 0 := by linear_combination (-1) * e358 + (-1) * z78 + z111 + z126 + (-1) * z127
  have z120 : x120 = 0 := by linear_combination e153 + z122 + (-1) * z126
  have z107 : x107 = 0 := by linear_combination e311 + (-1) * z44 + (-1) * z109 + z111 + (-1) * z121 + (-1) * z127
  have z54 : x54 = 0 := by linear_combination e394 + z55 + (-1) * z119
  have z110 : x110 = 0 := by linear_combination (-1) * e396 + z116 + z119 + z126
  have z68 : x68 = 0 := by linear_combination e399 + z44
  have z118 : x118 = 0 := e390
  have z84 : x84 = 0 := by linear_combination e355 + z68 + (-1) * z44
  have z80 : x80 = 0 := by linear_combination (-1) * e270 + z48 + (-1) * z49
  have z57 : x57 = 0 := by linear_combination (-1) * e99 + (-1) * z48 + z49
  have z70 : x70 = 0 := by linear_combination e371 + z44
  have z38 : x38 = 0 := by linear_combination e326 + z119 + (-1) * z70
  have z33 : x33 = 0 := by linear_combination (-1) * e147 + (-1) * z48 + z49
  have z95 : x95 = 0 := by linear_combination e343 + (-1) * z41 + z43 + z77 + (-1) * z109 + (-1) * z47 + (-1) * z121 + z127
  have z59 : x59 = 0 := by linear_combination (-1) * e316 + (-1) * z68 + z119 + (-1) * z90 + z95 + (-1) * z48 + z51 + (-1) * z55 + z122 + (-1) * z127
  have z106 : x106 = 0 := by linear_combination e349 + z107 + (-1) * z78 + z110
  have z72 : x72 = 0 := by linear_combination (-1) * e286 + (-1) * z80 + z68
  have z91 : x91 = 0 := by linear_combination e333 + z72 + z44 + (-1) * z121
  have z42 : x42 = 0 := by linear_combination h47 + z43 + z46 + (-1) * z47
  have z98 : x98 = 0 := by linear_combination e293 + (-1) * z48 + z44
  have z75 : x75 = 0 := by linear_combination e296 + z107 + z91 + (-1) * z95 + z127
  have z62 : x62 = 0 := by linear_combination (-1) * e175 + z46 + (-1) * z47
  have z60 : x60 = 0 := by linear_combination (-1) * e180 + z61 + z62
  have z40 : x40 = 0 := by linear_combination e166 + z41 + z44
  have z102 : x102 = 0 := by linear_combination (-1) * e302 + z119
  have z86 : x86 = 0 := by linear_combination h118 + z118
  have z115 : x115 = 0 := by linear_combination (-1) * e266 + z120 + (-1) * z121 + (-1) * z122
  have z83 : x83 = 0 := by linear_combination e272 + (-1) * z90 + (-1) * z48 + z115 + z122 + z91
  have z71 : x71 = 0 := by linear_combination (-1) * e304 + z68 + (-1) * z101 + z102
  have z67 : x67 = 0 := by linear_combination (-1) * e298 + (-1) * z68 + z71 + z75 + (-1) * z111 + z83 + (-1) * z91 + z95
  have z125 : x125 = 0 := by linear_combination (-1) * e260 + (-1) * z44
  have z103 : x103 = 0 := by linear_combination (-1) * h103 + z102
  have z79 : x79 = 0 := by linear_combination h78 + z111
  have z96 : x96 = 0 := by linear_combination (-1) * e289 + z44
  have z64 : x64 = 0 := by linear_combination (-1) * e56 + z68
  have z34 : x34 = 0 := by linear_combination (-1) * e149 + (-1) * z48
  have z73 : x73 = 0 := by linear_combination (-1) * e226 + z121 + z91
  have z36 : x36 = 0 := by linear_combination e167 + z37 + z44
  have z112 : x112 = 0 := by linear_combination (-1) * h113 + z48
  have z114 : x114 = 0 := by linear_combination (-1) * h114 + z112
  have z108 : x108 = 0 := by linear_combination (-1) * h44 + z44
  have z100 : x100 = 0 := by linear_combination h96 + z108
  have z92 : x92 = 0 := by linear_combination (-1) * e163 + (-1) * z108
  have z87 : x87 = 0 := by linear_combination (-1) * e241 + z68
  have z85 : x85 = 0 := by linear_combination h68 + z87
  have z69 : x69 = 0 := by linear_combination (-1) * h86 + z68
  have z93 : x93 = 0 := by linear_combination h125 + z125
  have z89 : x89 = 0 := by linear_combination (-1) * h89 + z73
  have z81 : x81 = 0 := by linear_combination e206 + (-1) * z49
  have z66 : x66 = 0 := by linear_combination (-1) * h66 + z64
  have z58 : x58 = 0 := by linear_combination e39 + (-1) * z34 + z42
  have z74 : x74 = 0 := by linear_combination e75 + z75
  have z1 : x1 = 0 := by linear_combination (-1) * e212 + z65 + (-1) * z67 + (-1) * z73 + z75 + (-1) * z81 + z83 + z89 + (-1) * z91 + z57 + z33 + (-1) * z97 + (-1) * z35 + (-1) * z41 + z43 + (-1) * z107 + (-1) * z49 + z51 + (-1) * z115 + (-1) * z121 + (-1) * z59
  have z113 : x113 = 0 := h112
  have z105 : x105 = 0 := h73
  have z123 : x123 = 0 := h122
  have z63 : x63 = 0 := h62
  have z45 : x45 = 0 := e125
  have z76 : x76 = 0 := h76
  have z124 : x124 = 0 := h124
  have z32 : x32 = 0 := h32
  have z29 : x29 = 0 := by linear_combination (-1) * e137
  have z28 : x28 = 0 := h27
  have z15 : x15 = 0 := by linear_combination (-1) * e128
  have z14 : x14 = 0 := h13
  have z13 : x13 = 0 := by linear_combination (-1) * e119
  have z12 : x12 = 0 := h11
  have z82 : x82 = 0 := by linear_combination (-1) * e7
  have z31 : x31 = 0 := by linear_combination (-1) * e105
  have z30 : x30 = 0 := h29
  have z88 : x88 = 0 := by linear_combination (-1) * e94
  have z25 : x25 = 0 := by linear_combination (-1) * e93
  have z24 : x24 = 0 := h23
  have z52 : x52 = 0 := by linear_combination (-1) * e81
  have z21 : x21 = 0 := by linear_combination (-1) * e80
  have z20 : x20 = 0 := h19
  have z11 : x11 = 0 := by linear_combination (-1) * e18
  have z9 : x9 = 0 := by linear_combination (-1) * e66
  have z8 : x8 = 0 := h7
  have z7 : x7 = 0 := by linear_combination (-1) * e60
  have z6 : x6 = 0 := h5
  have z5 : x5 = 0 := by linear_combination (-1) * e54
  have z4 : x4 = 0 := h3
  have z104 : x104 = 0 := h104
  have z99 : x99 = 0 := h99
  have z56 : x56 = 0 := h56
  have z50 : x50 = 0 := h50
  have z23 : x23 = 0 := by linear_combination (-1) * e30
  have z22 : x22 = 0 := h21
  have z17 : x17 = 0 := by linear_combination (-1) * e22
  have z16 : x16 = 0 := h15
  have z10 : x10 = 0 := h9
  have z0 : x0 = 0 := h0
  have z27 : x27 = 0 := by linear_combination (-1) * e0
  have z19 : x19 = 0 := by linear_combination (-1) * e6
  have z18 : x18 = 0 := h17
  have z3 : x3 = 0 := by linear_combination (-1) * e2
  have z2 : x2 = 0 := h1
  have z26 : x26 = 0 := h25
  exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127⟩

private theorem rigid : Rigid v (0,0,0,0,0,0,0) := by
  intro w h h0
  have h1 := ((((((h.right 0).right 0).right 0).right 0).right 0).right 1).zero 0 (by decide +kernel)
  have h2 := eqb ((((((h.right 0).right 0).right 0).right 0).right 0).right 1) (by decide +kernel)
  have h3 := ((((((h.right 0).right 0).right 0).right 0).right 1).right 0).zero 0 (by decide +kernel)
  have h4 := eqb ((((((h.right 0).right 0).right 0).right 0).right 1).right 0) (by decide +kernel)
  have h5 := ((((((h.right 0).right 0).right 0).right 0).right 1).right 1).zero 0 (by decide +kernel)
  have h6 := eqb ((((((h.right 0).right 0).right 0).right 0).right 1).right 1) (by decide +kernel)
  have h7 := ((((((h.right 0).right 0).right 0).right 1).right 0).right 0).zero 0 (by decide +kernel)
  have h8 := eqb ((((((h.right 0).right 0).right 0).right 1).right 0).right 0) (by decide +kernel)
  have h9 := ((((((h.right 0).right 0).right 0).right 1).right 0).right 1).zero 0 (by decide +kernel)
  have h10 := eqb ((((((h.right 0).right 0).right 0).right 1).right 0).right 1) (by decide +kernel)
  have h11 := ((((((h.right 0).right 0).right 0).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h12 := eqb ((((((h.right 0).right 0).right 0).right 1).right 1).right 0) (by decide +kernel)
  have h13 := ((((((h.right 0).right 0).right 0).right 1).right 1).right 1).zero 0 (by decide +kernel)
  have h14 := eqb ((((((h.right 0).right 0).right 0).right 1).right 1).right 1) (by decide +kernel)
  have h15 := ((((((h.right 0).right 0).right 1).right 0).right 0).right 0).zero 0 (by decide +kernel)
  have h16 := eqb ((((((h.right 0).right 0).right 1).right 0).right 0).right 0) (by decide +kernel)
  have h17 := ((((((h.right 0).right 0).right 1).right 0).right 0).right 1).zero 0 (by decide +kernel)
  have h18 := eqb ((((((h.right 0).right 0).right 1).right 0).right 0).right 1) (by decide +kernel)
  have h19 := ((((((h.right 0).right 0).right 1).right 0).right 1).right 0).zero 0 (by decide +kernel)
  have h20 := eqb ((((((h.right 0).right 0).right 1).right 0).right 1).right 0) (by decide +kernel)
  have h21 := ((((((h.right 0).right 0).right 1).right 0).right 1).right 1).zero 0 (by decide +kernel)
  have h22 := eqb ((((((h.right 0).right 0).right 1).right 0).right 1).right 1) (by decide +kernel)
  have h23 := ((((((h.right 0).right 0).right 1).right 1).right 0).right 0).zero 0 (by decide +kernel)
  have h24 := eqb ((((((h.right 0).right 0).right 1).right 1).right 0).right 0) (by decide +kernel)
  have h25 := ((((((h.right 0).right 0).right 1).right 1).right 0).right 1).zero 0 (by decide +kernel)
  have h26 := eqb ((((((h.right 0).right 0).right 1).right 1).right 0).right 1) (by decide +kernel)
  have h27 := ((((((h.right 0).right 0).right 1).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h28 := eqb ((((((h.right 0).right 0).right 1).right 1).right 1).right 0) (by decide +kernel)
  have h29 := ((((((h.right 0).right 0).right 1).right 1).right 1).right 1).zero 0 (by decide +kernel)
  have h30 := eqb ((((((h.right 0).right 0).right 1).right 1).right 1).right 1) (by decide +kernel)
  have h31 := eqb (dif (dif ((dif (dif (dif h))).right 1))) (by decide +kernel)
  have h32 := ((((((h.right 0).right 1).right 0).right 0).right 0).right 0).zero 0 (by decide +kernel)
  have h33 := ((dif (dif (dif ((dif h).right 0)))).right 0).zero 0 (by decide +kernel)
  have h34 := (dif ((dif ((dif (h.right 0)).right 1)).right 1)).zero 1 (by decide +kernel)
  have h35 := (dif (dif ((((dif h).right 1).right 1).right 0))).zero 1 (by decide +kernel)
  have h36 := (dif (dif ((dif ((h.right 0).right 1)).right 0))).zero 1 (by decide +kernel)
  have h37 := eqb ((dif ((((h.right 0).right 1).right 0).right 1)).right 0) (by decide +kernel)
  have h38 := (((((dif (dif h)).right 0).right 0).right 1).right 1).zero 0 (by decide +kernel)
  have h39 := eqb (dif ((dif (dif ((h.right 0).right 1))).right 1)) (by decide +kernel)
  have h40 := ((dif (dif ((dif (dif h)).right 0))).right 0).zero 0 (by decide +kernel)
  have h41 := eqb (((dif (((h.right 0).right 1).right 0)).right 1).right 0) (by decide +kernel)
  have h42 := (dif (dif ((((h.right 1).right 1).right 1).right 1))).zero 0 (by decide +kernel)
  have h43 := eqb (dif ((((dif (h.right 0)).right 1).right 1).right 1)) (by decide +kernel)
  have h44 := ((((((dif h).right 1).right 0).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h45 := (((((dif (h.right 0)).right 0).right 1).right 1).right 0).zero 1 (by decide +kernel)
  have h46 := ((dif ((dif ((dif h).right 1)).right 1)).right 0).zero 1 (by decide +kernel)
  have h47 := eqb ((dif ((((h.right 0).right 1).right 0).right 1)).right 1) (by decide +kernel)
  have h48 := (((((dif (dif h)).right 1).right 0).right 0).right 0).zero 1 (by decide +kernel)
  have h49 := eqb ((((dif ((h.right 0).right 1)).right 0).right 0).right 0) (by decide +kernel)
  have h50 := ((((((h.right 0).right 1).right 1).right 0).right 0).right 1).zero 0 (by decide +kernel)
  have h51 := eqb (dif (((dif ((dif h).right 1)).right 0).right 0)) (by decide +kernel)
  have h52 := (((((dif (h.right 0)).right 1).right 0).right 1).right 0).zero 0 (by decide +kernel)
  have h53 := eqb ((((((dif h).right 1).right 1).right 0).right 1).right 1) (by decide +kernel)
  have h54 := ((dif (dif (dif ((h.right 0).right 1)))).right 0).zero 1 (by decide +kernel)
  have h55 := eqb (dif ((((dif (dif h)).right 1).right 0).right 1)) (by decide +kernel)
  have h56 := ((((((h.right 0).right 1).right 1).right 1).right 0).right 0).zero 0 (by decide +kernel)
  have h57 := eqb (((dif ((dif (h.right 0)).right 1)).right 0).right 0) (by decide +kernel)
  have h58 := (((dif (dif ((h.right 0).right 1))).right 0).right 1).zero 0 (by decide +kernel)
  have h59 := (dif ((dif (dif (dif (dif h)))).right 0)).zero 1 (by decide +kernel)
  have h60 := (dif (((dif (dif (dif h))).right 1).right 1)).zero 0 (by decide +kernel)
  have h61 := (dif (dif (dif (((dif h).right 1).right 0)))).zero 1 (by decide +kernel)
  have h62 := ((((((h.right 0).right 1).right 1).right 1).right 1).right 1).zero 1 (by decide +kernel)
  have h63 := eqb ((((dif ((h.right 0).right 1)).right 1).right 1).right 1) (by decide +kernel)
  have h64 := ((((((dif h).right 0).right 1).right 0).right 0).right 1).zero 0 (by decide +kernel)
  have h65 := ((dif (dif ((dif (h.right 1)).right 0))).right 0).zero 1 (by decide +kernel)
  have h66 := (dif (((((h.right 1).right 0).right 0).right 0).right 0)).zero 0 (by decide +kernel)
  have h67 := ((dif ((dif (dif (h.right 1))).right 1)).right 1).zero 1 (by decide +kernel)
  have h68 := (dif (((((h.right 1).right 0).right 1).right 0).right 1)).zero 1 (by decide +kernel)
  have h69 := ((((dif ((dif h).right 0)).right 0).right 1).right 0).zero 1 (by decide +kernel)
  have h70 := ((dif ((((dif h).right 1).right 0).right 0)).right 1).zero 0 (by decide +kernel)
  have h71 := ((((dif (dif (dif h))).right 0).right 1).right 1).zero 1 (by decide +kernel)
  have h72 := (dif (dif ((((h.right 1).right 0).right 1).right 0))).zero 0 (by decide +kernel)
  have h73 := ((((((h.right 1).right 1).right 0).right 1).right 0).right 0).zero 1 (by decide +kernel)
  have h74 := ((dif (dif (dif ((h.right 1).right 0)))).right 1).zero 1 (by decide +kernel)
  have h75 := eqb ((((((dif h).right 0).right 0).right 1).right 0).right 1) (by decide +kernel)
  have h76 := ((((((h.right 1).right 0).right 0).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h77 := (dif (dif (((dif (dif h)).right 0).right 1))).zero 1 (by decide +kernel)
  have h78 := (((((dif (h.right 1)).right 0).right 1).right 1).right 1).zero 1 (by decide +kernel)
  have h79 := eqb ((dif (((dif (dif h)).right 0).right 1)).right 1) (by decide +kernel)
  have h80 := ((dif (dif (dif (dif (h.right 1))))).right 0).zero 1 (by decide +kernel)
  have h81 := eqb (((((dif (h.right 1)).right 1).right 0).right 0).right 0) (by decide +kernel)
  have h82 := ((dif ((dif ((dif h).right 0)).right 0)).right 1).zero 0 (by decide +kernel)
  have h83 := ((dif (dif ((dif (dif h)).right 1))).right 1).zero 1 (by decide +kernel)
  have h84 := ((dif ((((dif h).right 0).right 0).right 0)).right 0).zero 0 (by decide +kernel)
  have h85 := eqb ((dif (((dif (dif h)).right 1).right 0)).right 0) (by decide +kernel)
  have h86 := eqb ((((((h.right 1).right 0).right 0).right 0).right 1).right 0) (by decide +kernel)
  have h87 := (dif (((dif ((h.right 1).right 0)).right 0).right 1)).zero 0 (by decide +kernel)
  have h88 := ((((((dif h).right 0).right 1).right 1).right 0).right 0).zero 0 (by decide +kernel)
  have h89 := ((((dif ((h.right 1).right 0)).right 1).right 0).right 0).zero 1 (by decide +kernel)
  have h90 := (dif ((((dif (h.right 1)).right 1).right 1).right 0)).zero 1 (by decide +kernel)
  have h91 := eqb (((dif ((dif (h.right 1)).right 1)).right 0).right 1) (by decide +kernel)
  have h92 := (((dif (dif ((h.right 1).right 0))).right 0).right 0).zero 0 (by decide +kernel)
  have h93 := eqb ((((((dif h).right 0).right 1).right 1).right 1).right 0) (by decide +kernel)
  have h94 := (((dif (dif (dif (dif h)))).right 1).right 1).zero 0 (by decide +kernel)
  have h95 := eqb (dif (dif (dif (dif ((h.right 1).right 0))))) (by decide +kernel)
  have h96 := (((dif (((h.right 1).right 1).right 0)).right 1).right 0).zero 0 (by decide +kernel)
  have h97 := eqb (((dif (dif ((dif h).right 1))).right 0).right 0) (by decide +kernel)
  have h98 := (dif (((dif ((h.right 0).right 1)).right 0).right 0)).zero 0 (by decide +kernel)
  have h99 := ((((((h.right 1).right 1).right 0).right 0).right 0).right 1).zero 1 (by decide +kernel)
  have h100 := ((dif (((dif (h.right 1)).right 0).right 0)).right 0).zero 0 (by decide +kernel)
  have h101 := (dif ((((dif (h.right 1)).right 0).right 0).right 1)).zero 1 (by decide +kernel)
  have h102 := ((dif ((dif (dif (h.right 1))).right 0)).right 1).zero 0 (by decide +kernel)
  have h103 := eqb ((((((h.right 1).right 1).right 0).right 0).right 1).right 1) (by decide +kernel)
  have h104 := ((((((h.right 1).right 1).right 0).right 1).right 0).right 0).zero 0 (by decide +kernel)
  have h105 := eqb (((((dif (dif h)).right 0).right 1).right 0).right 0) (by decide +kernel)
  have h106 := (dif (dif ((dif ((h.right 1).right 1)).right 1))).zero 1 (by decide +kernel)
  have h107 := eqb ((dif (dif (((dif h).right 1).right 0))).right 1) (by decide +kernel)
  have h108 := ((((dif (dif (h.right 1))).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h109 := (dif ((dif ((dif (dif h)).right 0)).right 1)).zero 0 (by decide +kernel)
  have h110 := (dif ((dif (dif ((h.right 1).right 1))).right 1)).zero 0 (by decide +kernel)
  have h111 := (dif ((dif (((dif h).right 1).right 1)).right 1)).zero 1 (by decide +kernel)
  have h112 := ((((((h.right 1).right 1).right 1).right 0).right 0).right 0).zero 1 (by decide +kernel)
  have h113 := ((((((dif h).right 1).right 1).right 0).right 0).right 0).zero 0 (by decide +kernel)
  have h114 := (dif (((((h.right 1).right 1).right 1).right 0).right 0)).zero 0 (by decide +kernel)
  have h115 := eqb (dif ((dif (((h.right 1).right 1).right 1)).right 0)) (by decide +kernel)
  have h116 := ((dif (dif (((dif h).right 1).right 1))).right 0).zero 1 (by decide +kernel)
  have h117 := eqb (dif (((dif ((h.right 1).right 1)).right 0).right 1)) (by decide +kernel)
  have h118 := (((((dif (h.right 1)).right 1).right 0).right 1).right 1).zero 0 (by decide +kernel)
  have h119 := ((((dif ((h.right 1).right 1)).right 0).right 1).right 1).zero 1 (by decide +kernel)
  have h120 := (dif (((dif ((dif h).right 1)).right 1).right 1)).zero 1 (by decide +kernel)
  have h121 := (dif ((((dif (dif h)).right 0).right 0).right 0)).zero 0 (by decide +kernel)
  have h122 := ((((((h.right 1).right 1).right 1).right 1).right 0).right 1).zero 1 (by decide +kernel)
  have h123 := eqb ((dif ((dif ((h.right 1).right 1)).right 1)).right 1) (by decide +kernel)
  have h124 := ((((((h.right 1).right 1).right 1).right 1).right 1).right 0).zero 0 (by decide +kernel)
  have h125 := (((((dif (h.right 1)).right 1).right 1).right 1).right 0).zero 1 (by decide +kernel)
  have h126 := (dif (dif (dif (((dif h).right 1).right 1)))).zero 0 (by decide +kernel)
  have h127 := eqb (((dif (((dif h).right 1).right 1)).right 1).right 1) (by decide +kernel)
  have z := vanish
    (w (0,0,0,0,0,0,0)) (w (0,0,0,0,0,0,1)) (w (0,0,0,0,0,1,0)) (w (0,0,0,0,0,1,1)) (w (0,0,0,0,1,0,0)) (w (0,0,0,0,1,0,1)) (w (0,0,0,0,1,1,0)) (w (0,0,0,0,1,1,1)) (w (0,0,0,1,0,0,0)) (w (0,0,0,1,0,0,1)) (w (0,0,0,1,0,1,0)) (w (0,0,0,1,0,1,1)) (w (0,0,0,1,1,0,0)) (w (0,0,0,1,1,0,1)) (w (0,0,0,1,1,1,0)) (w (0,0,0,1,1,1,1)) (w (0,0,1,0,0,0,0)) (w (0,0,1,0,0,0,1)) (w (0,0,1,0,0,1,0)) (w (0,0,1,0,0,1,1)) (w (0,0,1,0,1,0,0)) (w (0,0,1,0,1,0,1)) (w (0,0,1,0,1,1,0)) (w (0,0,1,0,1,1,1)) (w (0,0,1,1,0,0,0)) (w (0,0,1,1,0,0,1)) (w (0,0,1,1,0,1,0)) (w (0,0,1,1,0,1,1)) (w (0,0,1,1,1,0,0)) (w (0,0,1,1,1,0,1)) (w (0,0,1,1,1,1,0)) (w (0,0,1,1,1,1,1)) (w (0,1,0,0,0,0,0)) (w (0,1,0,0,0,0,1)) (w (0,1,0,0,0,1,0)) (w (0,1,0,0,0,1,1)) (w (0,1,0,0,1,0,0)) (w (0,1,0,0,1,0,1)) (w (0,1,0,0,1,1,0)) (w (0,1,0,0,1,1,1)) (w (0,1,0,1,0,0,0)) (w (0,1,0,1,0,0,1)) (w (0,1,0,1,0,1,0)) (w (0,1,0,1,0,1,1)) (w (0,1,0,1,1,0,0)) (w (0,1,0,1,1,0,1)) (w (0,1,0,1,1,1,0)) (w (0,1,0,1,1,1,1)) (w (0,1,1,0,0,0,0)) (w (0,1,1,0,0,0,1)) (w (0,1,1,0,0,1,0)) (w (0,1,1,0,0,1,1)) (w (0,1,1,0,1,0,0)) (w (0,1,1,0,1,0,1)) (w (0,1,1,0,1,1,0)) (w (0,1,1,0,1,1,1)) (w (0,1,1,1,0,0,0)) (w (0,1,1,1,0,0,1)) (w (0,1,1,1,0,1,0)) (w (0,1,1,1,0,1,1)) (w (0,1,1,1,1,0,0)) (w (0,1,1,1,1,0,1)) (w (0,1,1,1,1,1,0)) (w (0,1,1,1,1,1,1)) (w (1,0,0,0,0,0,0)) (w (1,0,0,0,0,0,1)) (w (1,0,0,0,0,1,0)) (w (1,0,0,0,0,1,1)) (w (1,0,0,0,1,0,0)) (w (1,0,0,0,1,0,1)) (w (1,0,0,0,1,1,0)) (w (1,0,0,0,1,1,1)) (w (1,0,0,1,0,0,0)) (w (1,0,0,1,0,0,1)) (w (1,0,0,1,0,1,0)) (w (1,0,0,1,0,1,1)) (w (1,0,0,1,1,0,0)) (w (1,0,0,1,1,0,1)) (w (1,0,0,1,1,1,0)) (w (1,0,0,1,1,1,1)) (w (1,0,1,0,0,0,0)) (w (1,0,1,0,0,0,1)) (w (1,0,1,0,0,1,0)) (w (1,0,1,0,0,1,1)) (w (1,0,1,0,1,0,0)) (w (1,0,1,0,1,0,1)) (w (1,0,1,0,1,1,0)) (w (1,0,1,0,1,1,1)) (w (1,0,1,1,0,0,0)) (w (1,0,1,1,0,0,1)) (w (1,0,1,1,0,1,0)) (w (1,0,1,1,0,1,1)) (w (1,0,1,1,1,0,0)) (w (1,0,1,1,1,0,1)) (w (1,0,1,1,1,1,0)) (w (1,0,1,1,1,1,1)) (w (1,1,0,0,0,0,0)) (w (1,1,0,0,0,0,1)) (w (1,1,0,0,0,1,0)) (w (1,1,0,0,0,1,1)) (w (1,1,0,0,1,0,0)) (w (1,1,0,0,1,0,1)) (w (1,1,0,0,1,1,0)) (w (1,1,0,0,1,1,1)) (w (1,1,0,1,0,0,0)) (w (1,1,0,1,0,0,1)) (w (1,1,0,1,0,1,0)) (w (1,1,0,1,0,1,1)) (w (1,1,0,1,1,0,0)) (w (1,1,0,1,1,0,1)) (w (1,1,0,1,1,1,0)) (w (1,1,0,1,1,1,1)) (w (1,1,1,0,0,0,0)) (w (1,1,1,0,0,0,1)) (w (1,1,1,0,0,1,0)) (w (1,1,1,0,0,1,1)) (w (1,1,1,0,1,0,0)) (w (1,1,1,0,1,0,1)) (w (1,1,1,0,1,1,0)) (w (1,1,1,0,1,1,1)) (w (1,1,1,1,0,0,0)) (w (1,1,1,1,0,0,1)) (w (1,1,1,1,0,1,0)) (w (1,1,1,1,0,1,1)) (w (1,1,1,1,1,0,0)) (w (1,1,1,1,1,0,1)) (w (1,1,1,1,1,1,0)) (w (1,1,1,1,1,1,1))
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78 h79 h80 h81 h82 h83 h84 h85 h86 h87 h88 h89 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100 h101 h102 h103 h104 h105 h106 h107 h108 h109 h110 h111 h112 h113 h114 h115 h116 h117 h118 h119 h120 h121 h122 h123 h124 h125 h126 h127
  rcases z with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,a49,a50,a51,a52,a53,a54,a55,a56,a57,a58,a59,a60,a61,a62,a63,a64,a65,a66,a67,a68,a69,a70,a71,a72,a73,a74,a75,a76,a77,a78,a79,a80,a81,a82,a83,a84,a85,a86,a87,a88,a89,a90,a91,a92,a93,a94,a95,a96,a97,a98,a99,a100,a101,a102,a103,a104,a105,a106,a107,a108,a109,a110,a111,a112,a113,a114,a115,a116,a117,a118,a119,a120,a121,a122,a123,a124,a125,a126,a127⟩
  funext ⟨a,b,c,d,e,f,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · exact a9
  · exact a10
  · exact a11
  · exact a12
  · exact a13
  · exact a14
  · exact a15
  · exact a16
  · exact a17
  · exact a18
  · exact a19
  · exact a20
  · exact a21
  · exact a22
  · exact a23
  · exact a24
  · exact a25
  · exact a26
  · exact a27
  · exact a28
  · exact a29
  · exact a30
  · exact a31
  · exact a32
  · exact a33
  · exact a34
  · exact a35
  · exact a36
  · exact a37
  · exact a38
  · exact a39
  · exact a40
  · exact a41
  · exact a42
  · exact a43
  · exact a44
  · exact a45
  · exact a46
  · exact a47
  · exact a48
  · exact a49
  · exact a50
  · exact a51
  · exact a52
  · exact a53
  · exact a54
  · exact a55
  · exact a56
  · exact a57
  · exact a58
  · exact a59
  · exact a60
  · exact a61
  · exact a62
  · exact a63
  · exact a64
  · exact a65
  · exact a66
  · exact a67
  · exact a68
  · exact a69
  · exact a70
  · exact a71
  · exact a72
  · exact a73
  · exact a74
  · exact a75
  · exact a76
  · exact a77
  · exact a78
  · exact a79
  · exact a80
  · exact a81
  · exact a82
  · exact a83
  · exact a84
  · exact a85
  · exact a86
  · exact a87
  · exact a88
  · exact a89
  · exact a90
  · exact a91
  · exact a92
  · exact a93
  · exact a94
  · exact a95
  · exact a96
  · exact a97
  · exact a98
  · exact a99
  · exact a100
  · exact a101
  · exact a102
  · exact a103
  · exact a104
  · exact a105
  · exact a106
  · exact a107
  · exact a108
  · exact a109
  · exact a110
  · exact a111
  · exact a112
  · exact a113
  · exact a114
  · exact a115
  · exact a116
  · exact a117
  · exact a118
  · exact a119
  · exact a120
  · exact a121
  · exact a122
  · exact a123
  · exact a124
  · exact a125
  · exact a126
  · exact a127

abbrev J := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit
theorem witness : Seed 7 5 4251286 := by
  let i : J := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
  let F : Finset J := ([i, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))), Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))),
      Sum.inr (Sum.inr (Sum.inl ()))] : List J).toFinset
  refine ⟨X,inferInstance,inferInstance,v,(0,0,0,0,0,0,0),(0,0,0,0,0,0,1),F,i,?_,?_,?_,?_,?_,?_,?_,rigid,?_⟩
  · change Fintype.card J = 7
    simp [J]
  · unfold F i
    decide +kernel
  · change i ∈ F
    unfold F i
    decide +kernel
  · decide
  · rintro (_|_|_|_|_|_|⟨⟩) h <;> first | rfl | exact False.elim (h rfl)
  · rfl
  · rfl
  · rintro ⟨a,b,c,d,e,f,g⟩ h ha hb
    have e0 : a = 0 := h (Sum.inl ()) (by change (Sum.inl () : J) ∉ F; unfold F i; decide +kernel)
    have e1 : b = 0 := h (Sum.inr (Sum.inl ())) (by change (Sum.inr (Sum.inl ()) : J) ∉ F; unfold F i; decide +kernel)
    subst a b
    fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;> fin_cases g <;> first | rfl | exact (ha rfl).elim | exact (hb rfl).elim

#print axioms witness
end Gamma.Dense.Seven
