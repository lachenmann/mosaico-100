import B22LiteralNuevo

namespace H100.H22B

def EqsAhorro (n m J : Int) (d : Datos29) : Prop :=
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
  (((d.z0 - d.z4) * d.z20) + d.z19) = (((((4*d.z0)*d.z4)-1) * d.z24) + (J * d.z23)) ∧
  (J*d.z23)*(4*d.z26-1)-(4*d.z0)*d.z4=d.z27 ∧
  2*(J*d.z23)-d.z27=d.z28

def LiteralAhorro (a b : Nat) (J : Int) (d : Datos29) : Prop :=
  Pos29 d ∧ EqsAhorro (a+1 : Nat) (a+2*b+1 : Nat) J d

theorem margenPar (J f s t P lo hi : Int) (hJ : 0<J) (hf : 0<f) (hs : 0<s) (hhi : 0<hi)
    (par : ∃ j : Int,J=2*j) (elo : (J*f)*(4*s-1)-(4*t)*P=lo)
    (ehi : 2*(J*f)-lo=hi) : 0<2*((2*t)*P)-1-J*f := by
  obtain ⟨j,ej⟩ := par
  have hT := Int.mul_pos hJ hf
  have hh := Int.mul_nonneg (show 0≤4*s-4 by omega) (show 0≤J*f by omega)
  have hlt : J*f<(4*t)*P := by grind
  have he : J*f=2*(j*f) := by rw [ej]; grind
  have hk : (4*t)*P=2*((2*t)*P) := by grind
  omega

theorem ahorro_literalNuevo (a b : Nat) (J : Int) (hJ : 0<J) (par : ∃ j : Int,J=2*j) :
    (∃ d : Datos29, LiteralAhorro a b J d) ↔ ∃ d : Datos29, LiteralNuevo a b J d := by
  constructor
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e18,e19⟩ := eqs
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
    let M := 2*((2*d.z0)*d.z4)-1
    let T := J*d.z23
    have margen := margenPar J d.z23 d.z26 d.z0 d.z4 d.z27 d.z28 hJ p23 p26 p28 par e18 e19
    let v : Datos29 := {d with z25 := M-T}
    refine ⟨v,?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,margen,p26,p27,p28⟩
    · dsimp only [EqsNuevo,v,M,T]
      exact ⟨by omega,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,by simpa only [Int.mul_assoc,show (4:Int)=2*2 by decide] using e16,rfl,by grind,by grind⟩
  · rintro ⟨d,dom,eqs⟩
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := eqs
    refine ⟨d,dom,?_⟩
    dsimp only [EqsAhorro]
    exact ⟨by omega,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,by simpa only [Int.mul_assoc,show (4:Int)=2*2 by decide] using e16,by grind,by grind⟩

theorem ahorro_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) (lim : J≤((a+1:Nat):Int))
    (par : ∃ j : Int,J=2*j) :
    (∃ d : Datos29, LiteralAhorro a b J d) ↔ a &&& b=0 ∧ ∃ k : Nat,J=(2:Int)^k :=
  (ahorro_literalNuevo a b J hJ par).trans (literalNuevo_iff a b J ha hJ lim)

#print axioms ahorro_iff
end H100.H22B
