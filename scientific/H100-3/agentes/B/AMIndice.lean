import Puerto102

namespace H100AM
open H100.H22B H100.B4 H100.H2B H23.Puerto

set_option maxHeartbeats 0

/-- Reconstrucción del paso reflejado a la ventana ancha, sin usar el lema privado. -/
theorem indice_exacto {a b : Nat} {J : Int} {d : Datos29}
    (ha : 0<a) (hj : 0<J) (hd : Literal102 a b J d) :
    d.z4=Y d.z0 (a+2*b+1) := by
  have hd0 := hd
  obtain ⟨dom,eqs⟩ := hd
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
  let T := J*d.z23
  have hT := Int.mul_pos hj p23
  let v := {d with z27 := T+d.z28, z28 := d.z27}
  have hl : Literal117 a b J v := by
    refine ⟨?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,Int.add_pos hT p28,p27⟩
    · exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,
             by dsimp [v,T]; grind,by dsimp [v,T]; omega⟩
  have hp := (datos117 ha hj hl).1
  simpa only [v,forbit] using hp

#print axioms indice_exacto
end H100AM
