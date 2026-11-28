import B22Puerto

namespace H100.H22B
open H100.B4 H100.H2B

structure Datos32 where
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
  z29 : Int
  z30 : Int
  z31 : Int

def Pos32 (d : Datos32) : Prop :=
  0<d.z0 ∧ 0<d.z1 ∧ 0<d.z2 ∧ 0<d.z3 ∧ 0<d.z4 ∧ 0<d.z5 ∧ 0<d.z6 ∧ 0<d.z7 ∧ 0<d.z8 ∧ 0<d.z9 ∧ 0<d.z10 ∧ 0<d.z11 ∧ 0<d.z12 ∧ 0<d.z13 ∧ 0<d.z14 ∧ 0<d.z15 ∧ 0<d.z16 ∧ 0<d.z17 ∧ 0<d.z18 ∧ 0<d.z19 ∧ 0<d.z20 ∧ 0<d.z21 ∧ 0<d.z22 ∧ 0<d.z23 ∧ 0<d.z24 ∧ 0<d.z25 ∧ 0<d.z26 ∧ 0<d.z27 ∧ 0<d.z28 ∧ 0<d.z29 ∧ 0<d.z30 ∧ 0<d.z31

def Eqs32 (n m J : Int) (d : Datos32) : Prop :=
  (d.z0 * d.z0) = (1 + ((m * (2 + m)) * (d.z1 * d.z1))) ∧
  d.z1 = (m * d.z2) ∧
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
  (((d.z0 - d.z4) * d.z20) + d.z19) = ((((2 * ((2 * d.z0) * d.z4)) - 1) * d.z24) + d.z23) ∧
  (((2 * ((2 * d.z0) * d.z4)) - 1) - d.z23) = d.z25 ∧
  (d.z23 - (2 * (((2 * d.z0) * d.z4) - (((2 * d.z26) - 1) * d.z23)))) = d.z27 ∧
  ((2 * (((2 * d.z0) * d.z4) - (((2 * d.z26) - 1) * d.z23))) + d.z23) = d.z28 ∧
  (((2 - d.z0) * d.z4) + d.z3) = ((J * d.z29) + (((2 * (2 * d.z0)) - 5) * d.z30)) ∧
  (((2 * (2 * d.z0)) - 5) - (J * d.z29)) = d.z31

def Literal32 (a b : Nat) (J : Int) (d : Datos32) : Prop :=
  Pos32 d ∧ Eqs32 (a+1 : Nat) (a+2*b+1 : Nat) J d

theorem guardaNorma (m t v : Int) :
    t*t=1+(m*(2+m))*(v*v) ↔ t*t=D (m+1)*v*v+1 := by
  unfold D; grind

theorem literal32_puerto (a b : Nat) (J : Int) (hJ : 0<J) :
    (∃ d : Datos32, Literal32 a b J d) ↔ Puerto a b J := by
  constructor
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31⟩ := dom
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21⟩ := eqs
    refine ⟨d.z0,d.z1,d.z2,d.z3,d.z4,d.z6,d.z7,d.z19,d.z20,d.z23,
      ⟨p0,p1,p2,(guardaNorma _ _ _).mp e0,e1⟩,p3,p4,p6,p7,p19,p20,
      by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e2,⟨d.z5,p5,e3⟩,⟨d.z8,p8,e5⟩,?_,
      by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e13,⟨d.z21,p21,e14⟩,by omega,?_,?_,d.z29,p29,?_⟩
    · exact ⟨⟨d.z9,d.z10,d.z11,d.z12,d.z13,d.z14,d.z15,d.z16,d.z17,d.z18,
        ⟨p9,p10,p11,p12,p13,p14,p15,p16,p17,p18⟩,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e4,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e6,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e7,e8,e9,e10,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e11,e12⟩⟩
    · exact ⟨d.z24,d.z25,p24,p25,p23,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e16,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e17.symm⟩
    · exact ⟨d.z26,d.z27,d.z28,p26,p27,p28,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e18.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e19.symm⟩
    · exact ⟨d.z30,d.z31,p30,p31,Int.mul_pos hJ p29,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e20,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using e21.symm⟩
  · rintro ⟨t,h,q0,w,P,x,y,U,V,T,g,hw,hP,hx,hy,hU,hV,n1,⟨kp,hkp,ep⟩,
      ⟨ky,hky,ey⟩,⟨anc⟩,n2,⟨kn,hkn,en⟩,cut,
      ⟨qT,lT,hqT,hlT,hT,eqT,elT⟩,⟨s,lo,hi,hs,hlo,hhi,elo,ehi⟩,
      fac,hfac,qC,lC,hqC,hlC,_,eqC,elC⟩
    obtain ⟨ht,hh,hq0,ng,eg⟩ := g
    obtain ⟨u,v,C,ss,z,f,i,j,q,r,dom,a0,a1,a2,a3,a4,a5,a6,a7⟩ := anc
    obtain ⟨pu,pv,pC,pss,pz,pf,pi,pj,pq,pr⟩ := dom
    let d : Datos32 := ⟨t,h,q0,w,P,kp,x,y,ky,u,v,C,ss,z,f,i,j,q,r,U,V,kn,x-V,T,qT,lT,s,lo,hi,fac,qC,lC⟩
    refine ⟨d,?_,?_⟩
    · exact ⟨ht,hh,hq0,hw,hP,hkp,hx,hy,hky,pu,pv,pC,pss,pz,pf,pi,pj,pq,pr,hU,hV,hkn,cut,
        hT,hqT,hlT,hs,hlo,hhi,hfac,hqC,hlC⟩
    · dsimp only [Eqs32,d]
      exact ⟨(guardaNorma _ _ _).mpr ng,eg,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using n1,ep,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using a0,ey,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using a1,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using a2,a3,a4,a5,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using a6,a7,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using n2,en,rfl,
        by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using eqT,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using elT.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using elo.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using ehi.symm,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using eqC,by simpa only [Norma,D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc,show (2:Int)*2=4 by decide] using elC.symm⟩

theorem literal32_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) :
    (∃ d : Datos32, Literal32 a b J d) ↔ a &&& b=0 ∧ J ∣ (2:Int)^(a+2*b+1) :=
  (literal32_puerto a b J hJ).trans (puerto_iff a b J ha hJ)

#print axioms literal32_iff
end H100.H22B
