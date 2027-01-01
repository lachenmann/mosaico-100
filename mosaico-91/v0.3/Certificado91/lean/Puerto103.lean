import Certificado117

namespace H23.Puerto
open H100.H22B H100.B4 H100.H2B

theorem datos117 {a b : Nat} {J : Int} {d : Datos29} (ha : 0<a) (hJ : 0<J)
    (hd : Literal117 a b J d) :
    d.z4=F (2*d.z0) (a+2*b) ∧ J*d.z23=(2*d.z0)^(a+1) ∧
    4*(2:Int)^(a+2*b)≤2*d.z0 := by
  obtain ⟨dom,eqs⟩ := hd
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
  let m := a+2*b+1
  let T := J*d.z23
  have hT : 0<T := Int.mul_pos hJ p23
  have eg0 : d.z0*d.z0-1=(m:Int)*(2+(m:Int))*(d.z1*d.z1) := e0
  have hg : Guarda m d.z0 d.z1 (J*d.z2) := ⟨p0,p1,Int.mul_pos hJ p2,
    (guardaNorma (m:Int) d.z0 d.z1).mp (by omega),by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e1⟩
  have hmi : (0:Int)<m := by exact_mod_cast (show 0<m by dsimp [m];omega)
  have hp := Int.mul_le_mul_of_nonneg_left (show 1≤d.z5 by omega) (Int.le_of_lt hmi)
  have hy := Int.mul_le_mul_of_nonneg_left (show 1≤d.z8 by omega) (Int.le_of_lt p4)
  have fix : Fija117 (d.z0+d.z4) m d.z6 d.z7 := by
    refine ⟨d.z9,d.z10,d.z12,d.z13,d.z14,d.z17,d.z18,⟨p9,p10,p12,p13,p14,p17,p18⟩,e4,e6,?_,e8,by simpa only [Int.add_comm] using e11,e12⟩
    unfold Norma
    rw [coef_eq117 _ _ _ e6]
    exact e7
  have ep : d.z4=(m:Int)*d.z5 := e3
  have anc := (H22.Certificado117.equivalencia _ _ _ m (by dsimp [m]; omega)
    (by omega) (by omega) (by omega) p6 p7).mp fix
  have margen := margenDesplazado T d.z26 d.z0 d.z4 d.z27 d.z28 hT p26 p28 e17 e18
  rw [moduloD_eq] at e16
  have resta : RestoPos (d.z19+(d.z0-d.z4)*d.z20) (2*((2*d.z0)*d.z4)-1) T := by
    refine ⟨d.z24,2*((2*d.z0)*d.z4)-1-T,p24,margen,hT,?_,rfl⟩
    dsimp [T]; grind
  exact identidades a b ha d.z0 d.z1 (J*d.z2) T d.z3 d.z4 d.z6 d.z7 d.z19 d.z20 hg
    p3 p4 p6 p7 p19 p20 e2 ⟨d.z5,p5,e3⟩ ⟨d.z8,p8,e5⟩ anc e13 ⟨d.z21,p21,e14⟩ (by omega) resta

end H23.Puerto
