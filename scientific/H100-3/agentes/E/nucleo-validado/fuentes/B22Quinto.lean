import B22Desempate

namespace H100.H22B
open H100.B4 H100.H2B

def Eqs119 (n m J : Int) (d : Datos29) : Prop :=
  d.z0*d.z0-1=(m*(2+m))*(d.z1*d.z1) ∧
  d.z1 = (m * (J * d.z2)) ∧
  (d.z3 * d.z3) = (1 + (((d.z0 * d.z0) - 1) * (d.z4 * d.z4))) ∧
  d.z4 = (m * d.z5) ∧
  (d.z6 * d.z6) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z7 * d.z7))) ∧
  d.z7 = (d.z4 * d.z8) ∧
  (d.z9 * d.z9) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) ∧
  (d.z12 * d.z12) = (1 + (((d.z11 * d.z11) - 1) * (d.z13 * d.z13))) ∧
  d.z10 = ((d.z7 * d.z7) * d.z14) ∧
  d.z11 = ((d.z0 + d.z4) + (d.z9 * d.z15)) ∧
  d.z11 = (1 + (d.z7 * d.z16)) ∧
  d.z13 = ((d.z9 * d.z17) + d.z7) ∧
  d.z13 = (m + (d.z7 * d.z18)) ∧
  (d.z19 * d.z19) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z20 * d.z20))) ∧
  d.z20 = (n + (m * d.z21)) ∧
  (d.z6 - d.z20) = d.z22 ∧
  (((d.z0 - d.z4) * d.z20) + d.z19) = (((moduloD d.z0 d.z4) * d.z24) + (J * d.z23)) ∧
  (J*d.z23)*(4*d.z26-1)-moduloD d.z0 d.z4=d.z27 ∧
  2*(J*d.z23)-d.z27=d.z28

def Literal119 (a b : Nat) (J : Int) (d : Datos29) : Prop :=
  Pos29 d ∧ Eqs119 (a+1 : Nat) (a+2*b+1 : Nat) J d

theorem bordeCero (T s t P lo : Int) (hl : 0<lo)
    (elo : T*(4*s-1)-moduloD t P=lo) (nt : 2*((2*t)*P-T*(2*s-1)) ≠ T) :
    0<lo-1 := by
  rw [moduloD_eq] at elo
  by_cases eq : lo=1
  · have he : 2*((2*t)*P-T*(2*s-1))=T := by grind
    exact False.elim (nt he)
  · omega

theorem altoPar (J f s t P lo hi : Int) (hh : 0<hi) (par : ∃ j : Int,J=2*j)
    (elo : (J*f)*(4*s-1)-(4*t)*P=lo) (ehi : 2*(J*f)-lo=hi) : 0<hi-1 := by
  obtain ⟨j,rfl⟩ := par
  have he : hi=2*((j*f)*(3-4*s)+2*t*P) := by grind
  omega

theorem quinto_ahorro (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) (par : ∃ j : Int,J=2*j) :
    (∃ d : Datos29, Literal119 a b J d) ↔ ∃ d : Datos29, LiteralAhorro a b J d := by
  constructor
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
    let m := a+2*b+1
    let T := J*d.z23
    have hT : 0<T := Int.mul_pos hJ p23
    have eg0 : d.z0*d.z0-1=(m:Int)*(2+(m:Int))*(d.z1*d.z1) := e0
    have hg : Guarda m d.z0 d.z1 (J*d.z2) := ⟨p0,p1,Int.mul_pos hJ p2,
      (guardaNorma (m:Int) d.z0 d.z1).mp (by omega),by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e1⟩
    have anc : Nonempty (Ancla (d.z0+d.z4) m d.z6 d.z7) :=
      ⟨⟨d.z9,d.z10,d.z11,d.z12,d.z13,d.z14,d.z15,d.z16,d.z17,d.z18,
        ⟨p9,p10,p11,p12,p13,p14,p15,p16,p17,p18⟩,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e4,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e6,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e7,e8,e9,e10,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e11,e12⟩⟩
    have hmarg := margenDesplazado T d.z26 d.z0 d.z4 d.z27 d.z28 hT p26 p28 e17 e18
    have er := e16
    rw [moduloD_eq] at er
    have rest : RestoPos (d.z19+(d.z0-d.z4)*d.z20) (2*((2*d.z0)*d.z4)-1) T := by
      refine ⟨d.z24,2*((2*d.z0)*d.z4)-1-T,p24,hmarg,hT,?_,rfl⟩
      dsimp [T]; grind
    obtain ⟨pEq,tEq,big⟩ := identidades a b ha d.z0 d.z1 (J*d.z2) T d.z3 d.z4
      d.z6 d.z7 d.z19 d.z20 hg p3 p4 p6 p7 p19 p20 (by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e2) ⟨d.z5,p5,e3⟩ ⟨d.z8,p8,e5⟩
      anc (by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e13) ⟨d.z21,p21,e14⟩ (by omega) rest
    have nt := evitaMedio d.z0 a b p0 big (2*d.z26-1)
    rw [← pEq,← tEq] at nt
    have pl := bordeCero T d.z26 d.z0 d.z4 d.z27 p27 e17 nt
    have ph : 0<d.z28+1 := by omega
    let v : Datos29 := {d with z27 := d.z27-1, z28 := d.z28+1}
    refine ⟨v,?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,pl,ph⟩
    · dsimp only [v,EqsAhorro]
      rw [moduloD_eq] at e17
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,er,by omega,by omega⟩
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
    have ph := altoPar J d.z23 d.z26 d.z0 d.z4 d.z27 d.z28 p28 par e17 e18
    have pl : 0<d.z27+1 := by omega
    let v : Datos29 := {d with z27 := d.z27+1, z28 := d.z28-1}
    refine ⟨v,?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,pl,ph⟩
    · dsimp only [v,Eqs119]
      rw [moduloD_eq]
      exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,by omega,by omega⟩

theorem literal119_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) (lim : J≤((a+1:Nat):Int))
    (par : ∃ j : Int,J=2*j) :
    (∃ d : Datos29, Literal119 a b J d) ↔ a &&& b=0 ∧ ∃ k : Nat,J=(2:Int)^k :=
  (quinto_ahorro a b J ha hJ par).trans (ahorro_iff a b J ha hJ lim par)

#print axioms literal119_iff
end H100.H22B
