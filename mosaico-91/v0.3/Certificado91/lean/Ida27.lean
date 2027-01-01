import Ecuaciones102
import Tabla27

namespace E27.Terminal
open H100.H22B H23.Puerto
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem menos {x y z : Int} (h : y+z=x) : x-y=z := by omega
private theorem menos' {x y z : Int} (h : y+z=x) : y-x= -z := by omega
private theorem mas {x y z : Int} (h : y+z=x) : -y+x=z := by omega

theorem proyecta {a m J : Int} (h : Enteras a m J) :
    ∃ d : Datos29, Pos29 d ∧ Eqs102 a m J d := by
  obtain ⟨v,h⟩ := h
  have i70 : v.y15*v.y15-1=v.y70 := by rw [h.a37]; exact menos h.a42
  have i77 : (v.y15+v.y19)*(v.y15+v.y19)-1=v.y77 := by rw [h.a48,h.a49]; exact menos h.a50
  have i84 : v.y15+v.y19-1=v.y84 := by rw [h.a48]; exact menos h.a60
  have i85 : factor117 (v.y15+v.y19) v.y25=v.y85 := by
    rw [factor117,i84,i77,h.a57,h.a58,h.a61]
  have i86 : v.y85-2=v.y86 := menos h.a62
  have i97 : v.y15-v.y19= -v.y97 := menos' h.a80
  have i99 : moduloD v.y15 v.y19=v.y99 := by
    rw [moduloD,H100.B4.D,i77,i97,Int.neg_mul_neg,h.a81]
    exact menos h.a82
  have i101 : (v.y15-v.y19)*v.y32+v.y31=v.y101 := by
    rw [i97,Int.neg_mul,h.a83]
    exact mas h.a84
  have i105 : 4*v.y37-3=v.y105 := by rw [h.a88]; exact menos h.a89
  refine ⟨⟨v.y15,v.y16,v.y17,v.y18,v.y19,v.y20,v.y21,v.y22,v.y23,v.y24,v.y25,1,v.y26,v.y27,v.y28,1,1,v.y29,v.y30,v.y31,v.y32,v.y33,v.y34,v.y35,v.y36,1,v.y37,v.y38,v.y39⟩,
    ⟨h.p15,h.p16,h.p17,h.p18,h.p19,h.p20,h.p21,h.p22,h.p23,h.p24,h.p25,(show (0:Int)<1 by decide),h.p26,h.p27,h.p28,(show (0:Int)<1 by decide),(show (0:Int)<1 by decide),h.p29,h.p30,h.p31,h.p32,h.p33,h.p34,h.p35,h.p36,(show (0:Int)<1 by decide),h.p37,h.p38,h.p39⟩,?_⟩
  unfold Eqs102
  dsimp only
  refine ⟨?_,?_,?_,h.a47.symm,?_,h.a55.symm,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [i70,h.a35,h.a36,h.a38,h.a39]
  · rw [h.a40,h.a41]
  · rw [i70,h.a43,h.a44,h.a45,h.a46]
  · rw [i77,h.a51,h.a52,h.a53,h.a54]
  · rw [i77,h.a56,h.a57,h.a58,h.a59]
  · rw [coef117,i85,i86,h.a63,h.a64,h.a65,h.a66,h.a67]
  · rw [h.a52,h.a68]
  · rw [h.a69,h.a70]
  · rw [h.a71,h.a72]
  · rw [i77,h.a73,h.a74,h.a75,h.a76]
  · rw [h.a77,h.a78]
  · exact menos h.a79
  · rw [i101,i99,h.a85,h.a86,h.a87]
  · rw [i99,i105,h.a86,h.a90]; exact menos h.a91
  · rw [h.a86]; exact menos h.a92

#print axioms proyecta
end E27.Terminal
