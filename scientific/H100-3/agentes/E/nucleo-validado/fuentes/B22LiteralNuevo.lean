import B22Nuevo
import B22Literal32

namespace H100.H22B
open H100.B4 H100.H2B

structure Datos29 where
  z0 : Int
  z1 : Int
  z2 : Int
  z3 : Int
  z4 : Int
  z5 : Int
  z6 : Int
  z7 : Int
  z8 : Int
  z9 : Int
  z10 : Int
  z11 : Int
  z12 : Int
  z13 : Int
  z14 : Int
  z15 : Int
  z16 : Int
  z17 : Int
  z18 : Int
  z19 : Int
  z20 : Int
  z21 : Int
  z22 : Int
  z23 : Int
  z24 : Int
  z25 : Int
  z26 : Int
  z27 : Int
  z28 : Int

def Pos29 (d : Datos29) : Prop :=
  0<d.z0 ∧ 0<d.z1 ∧ 0<d.z2 ∧ 0<d.z3 ∧ 0<d.z4 ∧ 0<d.z5 ∧ 0<d.z6 ∧ 0<d.z7 ∧ 0<d.z8 ∧ 0<d.z9 ∧ 0<d.z10 ∧ 0<d.z11 ∧ 0<d.z12 ∧ 0<d.z13 ∧ 0<d.z14 ∧ 0<d.z15 ∧ 0<d.z16 ∧ 0<d.z17 ∧ 0<d.z18 ∧ 0<d.z19 ∧ 0<d.z20 ∧ 0<d.z21 ∧ 0<d.z22 ∧ 0<d.z23 ∧ 0<d.z24 ∧ 0<d.z25 ∧ 0<d.z26 ∧ 0<d.z27 ∧ 0<d.z28

def EqsNuevo (n m J : Int) (d : Datos29) : Prop :=
  (d.z0 * d.z0) = (1 + ((m * (2 + m)) * (d.z1 * d.z1))) ∧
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
  (((d.z0 - d.z4) * d.z20) + d.z19) = ((((2 * ((2 * d.z0) * d.z4)) - 1) * d.z24) + (J * d.z23)) ∧
  (((2 * ((2 * d.z0) * d.z4)) - 1) - (J * d.z23)) = d.z25 ∧
  ((J * d.z23) - (2 * (((2 * d.z0) * d.z4) - ((J * d.z23) * ((2 * d.z26) - 1))))) = d.z27 ∧
  ((J * d.z23) + (2 * (((2 * d.z0) * d.z4) - ((J * d.z23) * ((2 * d.z26) - 1))))) = d.z28

def LiteralNuevo (a b : Nat) (J : Int) (d : Datos29) : Prop :=
  Pos29 d ∧ EqsNuevo (a+1 : Nat) (a+2*b+1 : Nat) J d

theorem literalNuevo_puerto (a b : Nat) (J : Int) (hJ : 0<J) :
    (∃ d : Datos29, LiteralNuevo a b J d) ↔ PuertoNuevo a b J := by
  constructor
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := eqs
    refine ⟨d.z0,d.z1,d.z2,d.z23,⟨p2,p0,p1,Int.mul_pos hJ p2,
      (guardaNorma _ _ _).mp e0,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e1⟩,p23,d.z3,d.z4,d.z6,d.z7,d.z19,d.z20,
      p3,p4,p6,p7,p19,p20,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e2,⟨d.z5,p5,e3⟩,⟨d.z8,p8,e5⟩,?_,
      by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e13,⟨d.z21,p21,e14⟩,by omega,?_,?_⟩
    · exact ⟨⟨d.z9,d.z10,d.z11,d.z12,d.z13,d.z14,d.z15,d.z16,d.z17,d.z18,
        ⟨p9,p10,p11,p12,p13,p14,p15,p16,p17,p18⟩,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e4,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e6,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e7,e8,e9,e10,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e11,e12⟩⟩
    · exact ⟨d.z24,d.z25,p24,p25,Int.mul_pos hJ p23,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e16,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e17.symm⟩
    · exact ⟨d.z26,d.z27,d.z28,p26,p27,p28,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e18.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e19.symm⟩
  · rintro ⟨t,h,q0,qJ,⟨hq0,ht,hh,_,ng,eg⟩,hqJ,w,P,x,y,U,V,hw,hP,hx,hy,hU,hV,
      n1,⟨kp,hkp,ep⟩,⟨ky,hky,ey⟩,⟨anc⟩,n2,⟨kn,hkn,en⟩,cut,
      ⟨qT,lT,hqT,hlT,_,eqT,elT⟩,⟨s,lo,hi,hs,hlo,hhi,elo,ehi⟩⟩
    obtain ⟨u,v,C,ss,z,f,i,j,q,r,dom,a0,a1,a2,a3,a4,a5,a6,a7⟩ := anc
    obtain ⟨pu,pv,pC,pss,pz,pf,pi,pj,pq,pr⟩ := dom
    let d : Datos29 := ⟨t,h,q0,w,P,kp,x,y,ky,u,v,C,ss,z,f,i,j,q,r,U,V,kn,x-V,qJ,qT,lT,s,lo,hi⟩
    refine ⟨d,?_,?_⟩
    · exact ⟨ht,hh,hq0,hw,hP,hkp,hx,hy,hky,pu,pv,pC,pss,pz,pf,pi,pj,pq,pr,hU,hV,hkn,cut,hqJ,hqT,hlT,hs,hlo,hhi⟩
    · dsimp only [EqsNuevo,d]
      exact ⟨(guardaNorma _ _ _).mpr ng,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using eg,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using n1,ep,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using a0,ey,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using a1,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using a2,a3,a4,a5,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using a6,a7,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using n2,en,rfl,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using eqT,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using elT.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using elo.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using ehi.symm⟩

theorem literalNuevo_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) (lim : J≤((a+1:Nat):Int)) :
    (∃ d : Datos29, LiteralNuevo a b J d) ↔ a &&& b=0 ∧ ∃ k : Nat, J=(2:Int)^k :=
  (literalNuevo_puerto a b J hJ).trans (puertoNuevo_iff a b J ha hJ lim)

#print axioms literalNuevo_iff
end H100.H22B
