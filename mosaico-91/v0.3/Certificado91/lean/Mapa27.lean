import Coste27
import Tabla27
namespace E27.Formal
open H21.Enunciado M92.AM FJ10.Resultado
open E22.Cifras E22.Armonia E22.Puerto E27.Cambio E27.Terminal
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
variable {c : Clave} {e p : Nat}

theorem construye (h : Tabla c Filas e p) : (sistema c).admite e p := by
  apply (natural c e p).mpr
  obtain ⟨y2,y3,y4,y9,y12,y13,y5,y6,y7,y8,y10,y11,y40,y58,y62,y65,h1,h2⟩ := h
  obtain ⟨y14,y41,y43,y44,y45,y46,y47,y48,y49,y50,y51,y52,y53,y54,y55,y56,y57,y59,y60,y61,y63,y64,
    p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p40,p58,p62,p65,p14,p41,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p59,p60,p61,p63,p64,
    r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34⟩ := h1
  obtain ⟨v, hv⟩ := h2
  let z : Array Positivo := #[
    ⟨y2,p2⟩,
    ⟨y3,p3⟩,
    ⟨y4,p4⟩,
    ⟨y5,p5⟩,
    ⟨y6,p6⟩,
    ⟨y7,p7⟩,
    ⟨y8,p8⟩,
    ⟨y9,p9⟩,
    ⟨y10,p10⟩,
    ⟨y11,p11⟩,
    ⟨y12,p12⟩,
    ⟨y13,p13⟩,
    ⟨y14,p14⟩,
    ⟨v.y15,hv.p15⟩,
    ⟨v.y16,hv.p16⟩,
    ⟨v.y17,hv.p17⟩,
    ⟨v.y18,hv.p18⟩,
    ⟨v.y19,hv.p19⟩,
    ⟨v.y20,hv.p20⟩,
    ⟨v.y21,hv.p21⟩,
    ⟨v.y22,hv.p22⟩,
    ⟨v.y23,hv.p23⟩,
    ⟨v.y24,hv.p24⟩,
    ⟨v.y25,hv.p25⟩,
    ⟨v.y26,hv.p26⟩,
    ⟨v.y27,hv.p27⟩,
    ⟨v.y28,hv.p28⟩,
    ⟨v.y29,hv.p29⟩,
    ⟨v.y30,hv.p30⟩,
    ⟨v.y31,hv.p31⟩,
    ⟨v.y32,hv.p32⟩,
    ⟨v.y33,hv.p33⟩,
    ⟨v.y34,hv.p34⟩,
    ⟨v.y35,hv.p35⟩,
    ⟨v.y36,hv.p36⟩,
    ⟨v.y37,hv.p37⟩,
    ⟨v.y38,hv.p38⟩,
    ⟨v.y39,hv.p39⟩,
    ⟨y40,p40⟩,
    ⟨y41,p41⟩,
    ⟨y43,p43⟩,
    ⟨y44,p44⟩,
    ⟨y45,p45⟩,
    ⟨y46,p46⟩,
    ⟨y47,p47⟩,
    ⟨y48,p48⟩,
    ⟨y49,p49⟩,
    ⟨y50,p50⟩,
    ⟨y51,p51⟩,
    ⟨y52,p52⟩,
    ⟨y53,p53⟩,
    ⟨y54,p54⟩,
    ⟨y55,p55⟩,
    ⟨y56,p56⟩,
    ⟨y57,p57⟩,
    ⟨y58,p58⟩,
    ⟨y59,p59⟩,
    ⟨y60,p60⟩,
    ⟨y61,p61⟩,
    ⟨y62,p62⟩,
    ⟨y63,p63⟩,
    ⟨y64,p64⟩,
    ⟨y65,p65⟩,
    ⟨v.y66,hv.p66⟩,
    ⟨v.y67,hv.p67⟩,
    ⟨v.y68,hv.p68⟩,
    ⟨v.y69,hv.p69⟩,
    ⟨v.y70,hv.p70⟩,
    ⟨v.y71,hv.p71⟩,
    ⟨v.y72,hv.p72⟩,
    ⟨v.y73,hv.p73⟩,
    ⟨v.y74,hv.p74⟩,
    ⟨v.y75,hv.p75⟩,
    ⟨v.y76,hv.p76⟩,
    ⟨v.y77,hv.p77⟩,
    ⟨v.y78,hv.p78⟩,
    ⟨v.y79,hv.p79⟩,
    ⟨v.y80,hv.p80⟩,
    ⟨v.y81,hv.p81⟩,
    ⟨v.y82,hv.p82⟩,
    ⟨v.y83,hv.p83⟩,
    ⟨v.y84,hv.p84⟩,
    ⟨v.y85,hv.p85⟩,
    ⟨v.y86,hv.p86⟩,
    ⟨v.y87,hv.p87⟩,
    ⟨v.y88,hv.p88⟩,
    ⟨v.y89,hv.p89⟩,
    ⟨v.y90,hv.p90⟩,
    ⟨v.y91,hv.p91⟩,
    ⟨v.y92,hv.p92⟩,
    ⟨v.y93,hv.p93⟩,
    ⟨v.y94,hv.p94⟩,
    ⟨v.y95,hv.p95⟩,
    ⟨v.y96,hv.p96⟩,
    ⟨v.y97,hv.p97⟩,
    ⟨v.y98,hv.p98⟩,
    ⟨v.y99,hv.p99⟩,
    ⟨v.y100,hv.p100⟩,
    ⟨v.y101,hv.p101⟩,
    ⟨v.y102,hv.p102⟩,
    ⟨v.y103,hv.p103⟩,
    ⟨v.y104,hv.p104⟩,
    ⟨v.y105,hv.p105⟩,
    ⟨v.y106,hv.p106⟩]
  let y : Fin 104 → Positivo := fun i => z[i.val]'(show i.val < 104 from i.isLt)
  exact ⟨y,r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,hv.a35,hv.a36,hv.a37,hv.a38,hv.a39,hv.a40,hv.a41,hv.a42,hv.a43,hv.a44,hv.a45,hv.a46,hv.a47,hv.a48,hv.a49,hv.a50,hv.a51,hv.a52,hv.a53,hv.a54,hv.a55,hv.a56,hv.a57,hv.a58,hv.a59,hv.a60,hv.a61,hv.a62,hv.a63,hv.a64,hv.a65,hv.a66,hv.a67,hv.a68,hv.a69,hv.a70,hv.a71,hv.a72,hv.a73,hv.a74,hv.a75,hv.a76,hv.a77,hv.a78,hv.a79,hv.a80,hv.a81,hv.a82,hv.a83,hv.a84,hv.a85,hv.a86,hv.a87,hv.a88,hv.a89,hv.a90,hv.a91,hv.a92,True.intro⟩

theorem recupera (h : (sistema c).admite e p) : Tabla c Filas e p := by
  obtain ⟨y,h⟩ := (natural c e p).mp h
  obtain ⟨r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34,r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92,_⟩ := h
  refine ⟨(y 0).val,(y 1).val,(y 2).val,(y 7).val,(y 10).val,(y 11).val,(y 3).val,(y 4).val,(y 5).val,(y 6).val,(y 8).val,(y 9).val,(y 38).val,(y 55).val,(y 59).val,(y 62).val,?_,?_⟩
  · exact ⟨(y 12).val,(y 39).val,(y 40).val,(y 41).val,(y 42).val,(y 43).val,(y 44).val,(y 45).val,(y 46).val,(y 47).val,(y 48).val,(y 49).val,(y 50).val,(y 51).val,(y 52).val,(y 53).val,(y 54).val,(y 56).val,(y 57).val,(y 58).val,(y 60).val,(y 61).val,
      (y 0).property,(y 1).property,(y 2).property,(y 3).property,(y 4).property,(y 5).property,(y 6).property,(y 7).property,(y 8).property,(y 9).property,(y 10).property,(y 11).property,(y 38).property,(y 55).property,(y 59).property,(y 62).property,(y 12).property,(y 39).property,(y 40).property,(y 41).property,(y 42).property,(y 43).property,(y 44).property,(y 45).property,(y 46).property,(y 47).property,(y 48).property,(y 49).property,(y 50).property,(y 51).property,(y 52).property,(y 53).property,(y 54).property,(y 56).property,(y 57).property,(y 58).property,(y 60).property,(y 61).property,
      r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,r26,r27,r28,r29,r30,r31,r32,r33,r34⟩
  · exact ⟨⟨(y 13).val,(y 14).val,(y 15).val,(y 16).val,(y 17).val,(y 18).val,(y 19).val,(y 20).val,(y 21).val,(y 22).val,(y 23).val,(y 24).val,(y 25).val,(y 26).val,(y 27).val,(y 28).val,(y 29).val,(y 30).val,(y 31).val,(y 32).val,(y 33).val,(y 34).val,(y 35).val,(y 36).val,(y 37).val,(y 63).val,(y 64).val,(y 65).val,(y 66).val,(y 67).val,(y 68).val,(y 69).val,(y 70).val,(y 71).val,(y 72).val,(y 73).val,(y 74).val,(y 75).val,(y 76).val,(y 77).val,(y 78).val,(y 79).val,(y 80).val,(y 81).val,(y 82).val,(y 83).val,(y 84).val,(y 85).val,(y 86).val,(y 87).val,(y 88).val,(y 89).val,(y 90).val,(y 91).val,(y 92).val,(y 93).val,(y 94).val,(y 95).val,(y 96).val,(y 97).val,(y 98).val,(y 99).val,(y 100).val,(y 101).val,(y 102).val,(y 103).val⟩,
      ⟨(y 13).property,(y 14).property,(y 15).property,(y 16).property,(y 17).property,(y 18).property,(y 19).property,(y 20).property,(y 21).property,(y 22).property,(y 23).property,(y 24).property,(y 25).property,(y 26).property,(y 27).property,(y 28).property,(y 29).property,(y 30).property,(y 31).property,(y 32).property,(y 33).property,(y 34).property,(y 35).property,(y 36).property,(y 37).property,(y 63).property,(y 64).property,(y 65).property,(y 66).property,(y 67).property,(y 68).property,(y 69).property,(y 70).property,(y 71).property,(y 72).property,(y 73).property,(y 74).property,(y 75).property,(y 76).property,(y 77).property,(y 78).property,(y 79).property,(y 80).property,(y 81).property,(y 82).property,(y 83).property,(y 84).property,(y 85).property,(y 86).property,(y 87).property,(y 88).property,(y 89).property,(y 90).property,(y 91).property,(y 92).property,(y 93).property,(y 94).property,(y 95).property,(y 96).property,(y 97).property,(y 98).property,(y 99).property,(y 100).property,(y 101).property,(y 102).property,(y 103).property,
      r35,r36,r37,r38,r39,r40,r41,r42,r43,r44,r45,r46,r47,r48,r49,r50,r51,r52,r53,r54,r55,r56,r57,r58,r59,r60,r61,r62,r63,r64,r65,r66,r67,r68,r69,r70,r71,r72,r73,r74,r75,r76,r77,r78,r79,r80,r81,r82,r83,r84,r85,r86,r87,r88,r89,r90,r91,r92⟩⟩

theorem traduce (c : Clave) (e p : Nat) :
    Tabla c Filas e p ↔ (sistema c).admite e p := ⟨construye,recupera⟩

#print axioms construye
#print axioms recupera
#print axioms traduce
end E27.Formal
