import B22Quinto

namespace H100.H22B
open H100.B4 H100.H2B

def factor117 (a v : Int) := (a-1)*(((a*a)-1)*(v*v))
def coef117 (a v : Int) := (factor117 a v)*(factor117 a v-2)

def Eqs117 (n m J : Int) (d : Datos29) : Prop :=
  d.z0*d.z0-1=(m*(2+m))*(d.z1*d.z1) ∧
  d.z1 = (m * (J * d.z2)) ∧
  (d.z3 * d.z3) = (1 + (((d.z0 * d.z0) - 1) * (d.z4 * d.z4))) ∧
  d.z4 = (m * d.z5) ∧
  (d.z6 * d.z6) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z7 * d.z7))) ∧
  d.z7 = (d.z4 * d.z8) ∧
  (d.z9 * d.z9) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) ∧
  (d.z12 * d.z12) = (1 + ((coef117 (d.z0+d.z4) d.z10) * (d.z13 * d.z13))) ∧
  d.z10 = ((d.z7 * d.z7) * d.z14) ∧
  d.z13 = ((d.z9 * d.z17) + d.z7) ∧
  d.z13 = (m + (d.z7 * d.z18)) ∧
  (d.z19 * d.z19) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z20 * d.z20))) ∧
  d.z20 = (n + (m * d.z21)) ∧
  (d.z6 - d.z20) = d.z22 ∧
  (((d.z0 - d.z4) * d.z20) + d.z19) = (((moduloD d.z0 d.z4) * d.z24) + (J * d.z23)) ∧
  (J*d.z23)*(4*d.z26-1)-moduloD d.z0 d.z4=d.z27 ∧
  2*(J*d.z23)-d.z27=d.z28

def Literal117 (a b : Nat) (J : Int) (d : Datos29) : Prop :=
  Pos29 d ∧ Eqs117 (a+1 : Nat) (a+2*b+1 : Nat) J d

end H100.H22B
