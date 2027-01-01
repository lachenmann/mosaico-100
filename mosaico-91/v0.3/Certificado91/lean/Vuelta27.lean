import Ecuaciones102
import Huecos27
import Tabla27

namespace E27.Terminal
open H100.H22B H23.Puerto
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem levanta {a m J : Int} (hm : 1<m) (hj : 1<J)
    (h : ∃ d : Datos29, Pos29 d ∧ Eqs102 a m J d) : Enteras a m J := by
  obtain ⟨⟨y15,y16,y17,y18,y19,y20,y21,y22,y23,y24,y25,z11,y26,y27,y28,z15,z16,y29,y30,y31,y32,y33,y34,y35,y36,z25,y37,y38,y39⟩,dom,eqs⟩ := h
  unfold Pos29 at dom
  unfold Eqs102 at eqs
  dsimp only at dom eqs
  obtain ⟨p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,_,p26,p27,p28,_,_,p29,p30,p31,p32,p33,p34,p35,p36,_,p37,p38,p39⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16⟩ := eqs
  have hm0 : 0<m := by omega
  have hj0 : 0<J := by omega
  have hy : 1<y19 := by rw [e3]; exact Int.lt_of_lt_of_le hm (sube hm0 p20)
  have ho := orden p15 hy p18 e2
  obtain ⟨g77,g85,g99⟩ := cotas p15 hy p25
  let y66 := 2+m
  have p66 : 0<y66 := Int.add_pos (by decide) hm0
  let y67 := m*y66
  have p67 : 0<y67 := Int.mul_pos hm0 p66
  let y68 := y15*y15
  have p68 : 0<y68 := Int.mul_pos p15 p15
  let y69 := y16*y16
  have p69 : 0<y69 := Int.mul_pos p16 p16
  let y70 := y15*y15-1
  have p70 : 0<y70 := by rw [show y70=y15*y15-1 from rfl,e0]; exact Int.mul_pos (Int.mul_pos hm0 (by omega)) (Int.mul_pos p16 p16)
  let y71 := J*y17
  have p71 : 0<y71 := Int.mul_pos hj0 p17
  let y72 := y18*y18
  have p72 : 0<y72 := Int.mul_pos p18 p18
  let y73 := y19*y19
  have p73 : 0<y73 := Int.mul_pos p19 p19
  let y74 := y70*y73
  have p74 : 0<y74 := Int.mul_pos p70 p73
  let y75 := y15+y19
  have p75 : 0<y75 := Int.add_pos p15 p19
  let y76 := y75*y75
  have p76 : 0<y76 := Int.mul_pos p75 p75
  let y77 := y75*y75-1
  have p77 : 0<y77 := by dsimp [y77,y75]; omega
  let y78 := y21*y21
  have p78 : 0<y78 := Int.mul_pos p21 p21
  let y79 := y22*y22
  have p79 : 0<y79 := Int.mul_pos p22 p22
  let y80 := y77*y79
  have p80 : 0<y80 := Int.mul_pos p77 p79
  let y81 := y24*y24
  have p81 : 0<y81 := Int.mul_pos p24 p24
  let y82 := y25*y25
  have p82 : 0<y82 := Int.mul_pos p25 p25
  let y83 := y77*y82
  have p83 : 0<y83 := Int.mul_pos p77 p82
  let y84 := y75-1
  have p84 : 0<y84 := by dsimp [y84,y75]; omega
  let y85 := y84*y83
  have p85 : 0<y85 := Int.mul_pos p84 p83
  let y86 := y85-2
  have p86 : 0<y86 := by dsimp [y86,y85,y84,y83,y82,y77,y75]; omega
  let y87 := y85*y86
  have p87 : 0<y87 := Int.mul_pos p85 p86
  let y88 := y26*y26
  have p88 : 0<y88 := Int.mul_pos p26 p26
  let y89 := y27*y27
  have p89 : 0<y89 := Int.mul_pos p27 p27
  let y90 := y87*y89
  have p90 : 0<y90 := Int.mul_pos p87 p89
  let y91 := y24*y29
  have p91 : 0<y91 := Int.mul_pos p24 p29
  let y92 := y22*y30
  have p92 : 0<y92 := Int.mul_pos p22 p30
  let y93 := y31*y31
  have p93 : 0<y93 := Int.mul_pos p31 p31
  let y94 := y32*y32
  have p94 : 0<y94 := Int.mul_pos p32 p32
  let y95 := y77*y94
  have p95 : 0<y95 := Int.mul_pos p77 p94
  let y96 := m*y33
  have p96 : 0<y96 := Int.mul_pos hm0 p33
  let y97 := y19-y15
  have p97 : 0<y97 := by dsimp [y97]; omega
  let y98 := y97*y97
  have p98 : 0<y98 := Int.mul_pos p97 p97
  let y99 := moduloD y15 y19
  have p99 : 0<y99 := by dsimp [y99]; rw [moduloD_eq]; exact g99
  let y100 := y97*y32
  have p100 : 0<y100 := Int.mul_pos p97 p32
  let y102 := y99*y36
  have p102 : 0<y102 := Int.mul_pos p99 p36
  let y103 := J*y35
  have p103 : 0<y103 := Int.mul_pos hj0 p35
  let y101 := y102+y103
  have p101 : 0<y101 := Int.add_pos p102 p103
  let y104 := 4*y37
  have p104 : 0<y104 := Int.mul_pos (by decide) p37
  let y105 := 4*y37-3
  have p105 : 0<y105 := by dsimp [y105]; omega
  let y106 := y105*y103
  have p106 : 0<y106 := Int.mul_pos p105 p103
  have eq99 : y98+y99=y77 := by
    have neg : y15-y19= -y97 := by dsimp [y97]; omega
    dsimp [y99,moduloD,H100.B4.D,y77,y75,y98]
    rw [neg,Int.neg_mul_neg]
    omega
  have eq101 : y100+y101=y31 := by
    have neg : y15-y19= -y97 := by dsimp [y97]; omega
    rw [neg,Int.neg_mul] at e14
    change -(y97*y32)+y31=y101 at e14
    unfold y100
    omega
  refine ⟨⟨y15,y16,y17,y18,y19,y20,y21,y22,y23,y24,y25,y26,y27,y28,y29,y30,y31,y32,y33,y34,y35,y36,y37,y38,y39,y66,y67,y68,y69,y70,y71,y72,y73,y74,y75,y76,y77,y78,y79,y80,y81,y82,y83,y84,y85,y86,y87,y88,y89,y90,y91,y92,y93,y94,y95,y96,y97,y98,y99,y100,y101,y102,y103,y104,y105,y106⟩,
    ⟨p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78,p79,p80,p81,p82,p83,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97,p98,p99,p100,p101,p102,p103,p104,p105,p106,
    rfl,rfl,rfl,rfl,e0.symm,rfl,e1.symm,?_,rfl,rfl,rfl,e2.symm,e3.symm,
    rfl,rfl,?_,rfl,rfl,rfl,e4.symm,e5.symm,rfl,rfl,rfl,e6.symm,?_,rfl,?_,rfl,
    rfl,rfl,rfl,e7.symm,e8.symm,rfl,e9.symm,rfl,e10.symm,rfl,rfl,rfl,e11.symm,rfl,
    e12.symm,?_,?_,rfl,eq99,rfl,eq101,rfl,rfl,rfl,rfl,?_,rfl,?_,?_⟩⟩
  · dsimp [y70,y68]; omega
  · dsimp [y77,y76]; omega
  · dsimp [y84]; omega
  · dsimp [y86]; omega
  · change y32+y34=y21
    omega
  · dsimp [y97]; omega
  · dsimp [y105,y104]; omega
  · change (4*y37-3)*(J*y35)+y38=moduloD y15 y19
    omega
  · change y38+y39=J*y35
    omega

#print axioms levanta
end E27.Terminal
