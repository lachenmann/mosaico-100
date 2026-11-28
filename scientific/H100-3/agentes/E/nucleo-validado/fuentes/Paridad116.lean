import B22Quinto

namespace H100.H22B
open H100.B4 H100.H2B

theorem potencia119 (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J)
    (d : Datos29) (hh : Literal119 a b J d) : ∃ k : Nat, J=(2:Int)^k := by
  obtain ⟨dom,eqs⟩ := hh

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
  obtain ⟨_,_,_,normaGuarda,eGuarda⟩ := hg
  have divisor : J ∣ d.z1 := ⟨(m:Int)*d.z2,by change d.z1=(m:Int)*(J*d.z2) at eGuarda; grind⟩
  exact H22.Calendario.sonido J d.z0 d.z1 (D ((m:Int)+1)) (a+1) hJ divisor
    (by change d.z0*d.z0=D ((m:Int)+1)*d.z1*d.z1+1 at normaGuarda; grind)
    ⟨d.z23,tEq.symm⟩

theorem potenciaPar116 (J : Int) (hJ : 1<J) (p : ∃ k : Nat,J=(2:Int)^k) :
    ∃ j : Int,J=2*j := by
  obtain ⟨k,rfl⟩ := p
  cases k with
  | zero => simp at hJ
  | succ k => exact ⟨2^k,by rw [Int.pow_succ]; grind⟩

theorem literal119_sinPar (a b : Nat) (J : Int) (ha : 0<a) (hJ : 1<J)
    (lim : J≤((a+1:Nat):Int)) :
    (∃ d : Datos29, Literal119 a b J d) ↔ a &&& b=0 ∧ ∃ k : Nat,J=(2:Int)^k := by
  constructor
  · rintro ⟨d,hd⟩
    have par := potenciaPar116 J hJ (potencia119 a b J ha (by omega) d hd)
    exact (literal119_iff a b J ha (by omega) lim par).mp ⟨d,hd⟩
  · rintro h
    exact (literal119_iff a b J ha (by omega) lim (potenciaPar116 J hJ h.2)).mpr h

#print axioms literal119_sinPar
end H100.H22B
