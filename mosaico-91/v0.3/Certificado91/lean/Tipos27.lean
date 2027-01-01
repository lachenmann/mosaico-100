import Tabla27

namespace E27.Terminal
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

private theorem aInt {n : Nat} (p : 0<n) : 0<(n:Int) := Int.ofNat_lt.mpr p
private theorem aNat {z : Int} (p : 0<z) : 0<z.toNat := by omega
private theorem copia {z : Int} (p : 0<z) : (z.toNat:Int)=z := Int.toNat_of_nonneg (Int.le_of_lt p)
private theorem suma {x y z : Nat} (h : x+y=z) : (x:Int)+(y:Int)=(z:Int) := by
  rw [←Int.natCast_add,h]
private theorem prod {x y z : Nat} (h : x*y=z) : (x:Int)*(y:Int)=(z:Int) := by
  rw [←Int.natCast_mul,h]
private theorem bajaSuma {x y z : Int} {p q r : Nat}
    (hp : (p:Int)=x) (hq : (q:Int)=y) (hr : (r:Int)=z) (h : x+y=z) : p+q=r := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_add,hp,hq,hr,h]
private theorem bajaProd {x y z : Int} {p q r : Nat}
    (hp : (p:Int)=x) (hq : (q:Int)=y) (hr : (r:Int)=z) (h : x*y=z) : p*q=r := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,hp,hq,hr,h]

theorem conversion {a m J : Nat} :
    Filas a m J ↔ Enteras (a:Int) (m:Int) (J:Int) := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨⟨v.y15,v.y16,v.y17,v.y18,v.y19,v.y20,v.y21,v.y22,v.y23,v.y24,v.y25,v.y26,v.y27,v.y28,v.y29,v.y30,v.y31,v.y32,v.y33,v.y34,v.y35,v.y36,v.y37,v.y38,v.y39,v.y66,v.y67,v.y68,v.y69,v.y70,v.y71,v.y72,v.y73,v.y74,v.y75,v.y76,v.y77,v.y78,v.y79,v.y80,v.y81,v.y82,v.y83,v.y84,v.y85,v.y86,v.y87,v.y88,v.y89,v.y90,v.y91,v.y92,v.y93,v.y94,v.y95,v.y96,v.y97,v.y98,v.y99,v.y100,v.y101,v.y102,v.y103,v.y104,v.y105,v.y106⟩,
      ⟨aInt h.p15,aInt h.p16,aInt h.p17,aInt h.p18,aInt h.p19,aInt h.p20,aInt h.p21,aInt h.p22,aInt h.p23,aInt h.p24,aInt h.p25,aInt h.p26,aInt h.p27,aInt h.p28,aInt h.p29,aInt h.p30,aInt h.p31,aInt h.p32,aInt h.p33,aInt h.p34,aInt h.p35,aInt h.p36,aInt h.p37,aInt h.p38,aInt h.p39,aInt h.p66,aInt h.p67,aInt h.p68,aInt h.p69,aInt h.p70,aInt h.p71,aInt h.p72,aInt h.p73,aInt h.p74,aInt h.p75,aInt h.p76,aInt h.p77,aInt h.p78,aInt h.p79,aInt h.p80,aInt h.p81,aInt h.p82,aInt h.p83,aInt h.p84,aInt h.p85,aInt h.p86,aInt h.p87,aInt h.p88,aInt h.p89,aInt h.p90,aInt h.p91,aInt h.p92,aInt h.p93,aInt h.p94,aInt h.p95,aInt h.p96,aInt h.p97,aInt h.p98,aInt h.p99,aInt h.p100,aInt h.p101,aInt h.p102,aInt h.p103,aInt h.p104,aInt h.p105,aInt h.p106,
      suma h.a35,
      prod h.a36,
      prod h.a37,
      prod h.a38,
      prod h.a39,
      prod h.a40,
      prod h.a41,
      suma h.a42,
      prod h.a43,
      prod h.a44,
      prod h.a45,
      suma h.a46,
      prod h.a47,
      suma h.a48,
      prod h.a49,
      suma h.a50,
      prod h.a51,
      prod h.a52,
      prod h.a53,
      suma h.a54,
      prod h.a55,
      prod h.a56,
      prod h.a57,
      prod h.a58,
      suma h.a59,
      suma h.a60,
      prod h.a61,
      suma h.a62,
      prod h.a63,
      prod h.a64,
      prod h.a65,
      prod h.a66,
      suma h.a67,
      prod h.a68,
      prod h.a69,
      suma h.a70,
      prod h.a71,
      suma h.a72,
      prod h.a73,
      prod h.a74,
      prod h.a75,
      suma h.a76,
      prod h.a77,
      suma h.a78,
      suma h.a79,
      suma h.a80,
      prod h.a81,
      suma h.a82,
      prod h.a83,
      suma h.a84,
      prod h.a85,
      prod h.a86,
      suma h.a87,
      prod h.a88,
      suma h.a89,
      prod h.a90,
      suma h.a91,
      suma h.a92⟩⟩
  · rintro ⟨v,h⟩
    exact ⟨⟨v.y15.toNat,v.y16.toNat,v.y17.toNat,v.y18.toNat,v.y19.toNat,v.y20.toNat,v.y21.toNat,v.y22.toNat,v.y23.toNat,v.y24.toNat,v.y25.toNat,v.y26.toNat,v.y27.toNat,v.y28.toNat,v.y29.toNat,v.y30.toNat,v.y31.toNat,v.y32.toNat,v.y33.toNat,v.y34.toNat,v.y35.toNat,v.y36.toNat,v.y37.toNat,v.y38.toNat,v.y39.toNat,v.y66.toNat,v.y67.toNat,v.y68.toNat,v.y69.toNat,v.y70.toNat,v.y71.toNat,v.y72.toNat,v.y73.toNat,v.y74.toNat,v.y75.toNat,v.y76.toNat,v.y77.toNat,v.y78.toNat,v.y79.toNat,v.y80.toNat,v.y81.toNat,v.y82.toNat,v.y83.toNat,v.y84.toNat,v.y85.toNat,v.y86.toNat,v.y87.toNat,v.y88.toNat,v.y89.toNat,v.y90.toNat,v.y91.toNat,v.y92.toNat,v.y93.toNat,v.y94.toNat,v.y95.toNat,v.y96.toNat,v.y97.toNat,v.y98.toNat,v.y99.toNat,v.y100.toNat,v.y101.toNat,v.y102.toNat,v.y103.toNat,v.y104.toNat,v.y105.toNat,v.y106.toNat⟩,
      ⟨aNat h.p15,aNat h.p16,aNat h.p17,aNat h.p18,aNat h.p19,aNat h.p20,aNat h.p21,aNat h.p22,aNat h.p23,aNat h.p24,aNat h.p25,aNat h.p26,aNat h.p27,aNat h.p28,aNat h.p29,aNat h.p30,aNat h.p31,aNat h.p32,aNat h.p33,aNat h.p34,aNat h.p35,aNat h.p36,aNat h.p37,aNat h.p38,aNat h.p39,aNat h.p66,aNat h.p67,aNat h.p68,aNat h.p69,aNat h.p70,aNat h.p71,aNat h.p72,aNat h.p73,aNat h.p74,aNat h.p75,aNat h.p76,aNat h.p77,aNat h.p78,aNat h.p79,aNat h.p80,aNat h.p81,aNat h.p82,aNat h.p83,aNat h.p84,aNat h.p85,aNat h.p86,aNat h.p87,aNat h.p88,aNat h.p89,aNat h.p90,aNat h.p91,aNat h.p92,aNat h.p93,aNat h.p94,aNat h.p95,aNat h.p96,aNat h.p97,aNat h.p98,aNat h.p99,aNat h.p100,aNat h.p101,aNat h.p102,aNat h.p103,aNat h.p104,aNat h.p105,aNat h.p106,
      bajaSuma (show ((2:Nat):Int)=2 from rfl) (show ((m:Nat):Int)=m from rfl) (copia h.p66) h.a35,
      bajaProd (show ((m:Nat):Int)=m from rfl) (copia h.p66) (copia h.p67) h.a36,
      bajaProd (copia h.p15) (copia h.p15) (copia h.p68) h.a37,
      bajaProd (copia h.p16) (copia h.p16) (copia h.p69) h.a38,
      bajaProd (copia h.p67) (copia h.p69) (copia h.p70) h.a39,
      bajaProd (show ((J:Nat):Int)=J from rfl) (copia h.p17) (copia h.p71) h.a40,
      bajaProd (show ((m:Nat):Int)=m from rfl) (copia h.p71) (copia h.p16) h.a41,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p70) (copia h.p68) h.a42,
      bajaProd (copia h.p18) (copia h.p18) (copia h.p72) h.a43,
      bajaProd (copia h.p19) (copia h.p19) (copia h.p73) h.a44,
      bajaProd (copia h.p70) (copia h.p73) (copia h.p74) h.a45,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p74) (copia h.p72) h.a46,
      bajaProd (show ((m:Nat):Int)=m from rfl) (copia h.p20) (copia h.p19) h.a47,
      bajaSuma (copia h.p15) (copia h.p19) (copia h.p75) h.a48,
      bajaProd (copia h.p75) (copia h.p75) (copia h.p76) h.a49,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p77) (copia h.p76) h.a50,
      bajaProd (copia h.p21) (copia h.p21) (copia h.p78) h.a51,
      bajaProd (copia h.p22) (copia h.p22) (copia h.p79) h.a52,
      bajaProd (copia h.p77) (copia h.p79) (copia h.p80) h.a53,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p80) (copia h.p78) h.a54,
      bajaProd (copia h.p19) (copia h.p23) (copia h.p22) h.a55,
      bajaProd (copia h.p24) (copia h.p24) (copia h.p81) h.a56,
      bajaProd (copia h.p25) (copia h.p25) (copia h.p82) h.a57,
      bajaProd (copia h.p77) (copia h.p82) (copia h.p83) h.a58,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p83) (copia h.p81) h.a59,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p84) (copia h.p75) h.a60,
      bajaProd (copia h.p84) (copia h.p83) (copia h.p85) h.a61,
      bajaSuma (show ((2:Nat):Int)=2 from rfl) (copia h.p86) (copia h.p85) h.a62,
      bajaProd (copia h.p85) (copia h.p86) (copia h.p87) h.a63,
      bajaProd (copia h.p26) (copia h.p26) (copia h.p88) h.a64,
      bajaProd (copia h.p27) (copia h.p27) (copia h.p89) h.a65,
      bajaProd (copia h.p87) (copia h.p89) (copia h.p90) h.a66,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p90) (copia h.p88) h.a67,
      bajaProd (copia h.p79) (copia h.p28) (copia h.p25) h.a68,
      bajaProd (copia h.p24) (copia h.p29) (copia h.p91) h.a69,
      bajaSuma (copia h.p91) (copia h.p22) (copia h.p27) h.a70,
      bajaProd (copia h.p22) (copia h.p30) (copia h.p92) h.a71,
      bajaSuma (show ((m:Nat):Int)=m from rfl) (copia h.p92) (copia h.p27) h.a72,
      bajaProd (copia h.p31) (copia h.p31) (copia h.p93) h.a73,
      bajaProd (copia h.p32) (copia h.p32) (copia h.p94) h.a74,
      bajaProd (copia h.p77) (copia h.p94) (copia h.p95) h.a75,
      bajaSuma (show ((1:Nat):Int)=1 from rfl) (copia h.p95) (copia h.p93) h.a76,
      bajaProd (show ((m:Nat):Int)=m from rfl) (copia h.p33) (copia h.p96) h.a77,
      bajaSuma (show ((a:Nat):Int)=a from rfl) (copia h.p96) (copia h.p32) h.a78,
      bajaSuma (copia h.p32) (copia h.p34) (copia h.p21) h.a79,
      bajaSuma (copia h.p15) (copia h.p97) (copia h.p19) h.a80,
      bajaProd (copia h.p97) (copia h.p97) (copia h.p98) h.a81,
      bajaSuma (copia h.p98) (copia h.p99) (copia h.p77) h.a82,
      bajaProd (copia h.p97) (copia h.p32) (copia h.p100) h.a83,
      bajaSuma (copia h.p100) (copia h.p101) (copia h.p31) h.a84,
      bajaProd (copia h.p99) (copia h.p36) (copia h.p102) h.a85,
      bajaProd (show ((J:Nat):Int)=J from rfl) (copia h.p35) (copia h.p103) h.a86,
      bajaSuma (copia h.p102) (copia h.p103) (copia h.p101) h.a87,
      bajaProd (show ((4:Nat):Int)=4 from rfl) (copia h.p37) (copia h.p104) h.a88,
      bajaSuma (show ((3:Nat):Int)=3 from rfl) (copia h.p105) (copia h.p104) h.a89,
      bajaProd (copia h.p105) (copia h.p103) (copia h.p106) h.a90,
      bajaSuma (copia h.p106) (copia h.p38) (copia h.p99) h.a91,
      bajaSuma (copia h.p38) (copia h.p39) (copia h.p103) h.a92⟩⟩

#print axioms conversion
end E27.Terminal
