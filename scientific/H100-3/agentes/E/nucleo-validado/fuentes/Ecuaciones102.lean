import Eqs117

namespace H23.Puerto
open H100.H22B

def Eqs102 (n m J : Int) (d : Datos29) : Prop :=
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
  moduloD d.z0 d.z4-(4*d.z26-3)*(J*d.z23)=d.z27 ∧
  (J*d.z23)-d.z27=d.z28

def Literal102 (a b : Nat) (J : Int) (d : Datos29) : Prop :=
  Pos29 d ∧ Eqs102 (a+1 : Nat) (a+2*b+1 : Nat) J d

end H23.Puerto
