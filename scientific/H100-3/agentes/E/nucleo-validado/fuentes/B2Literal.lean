import B2Nucleo

namespace H100.H2B
open H100.B4
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 10000

structure Datos92 where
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
  z32 : Int
  z33 : Int
  z34 : Int
  z35 : Int
  z36 : Int
  z37 : Int
  z38 : Int
  z39 : Int

def Dominio92 (d : Datos92) : Prop :=
  0<d.z0 ∧ 0<d.z1 ∧ 0<d.z2 ∧ 0<d.z3 ∧ 0<d.z4 ∧ 0<d.z5 ∧ 0<d.z6 ∧ 0<d.z7 ∧ 0<d.z8 ∧ 0<d.z9 ∧ 0<d.z10 ∧ 0<d.z11 ∧ 0<d.z12 ∧ 0<d.z13 ∧ 0<d.z14 ∧ 0<d.z15 ∧ 0<d.z16 ∧ 0<d.z17 ∧ 0<d.z18 ∧ 0<d.z19 ∧ 0<d.z20 ∧ 0<d.z21 ∧ 0<d.z22 ∧ 0<d.z23 ∧ 0<d.z24 ∧ 0<d.z25 ∧ 0<d.z26 ∧ 0<d.z27 ∧ 0<d.z28 ∧ 0<d.z29 ∧ 0<d.z30 ∧ 0<d.z31 ∧ 0<d.z32 ∧ 0<d.z33 ∧ 0<d.z34 ∧ 0<d.z35 ∧ 0<d.z36 ∧ 0<d.z37 ∧ 0<d.z38 ∧ 0<d.z39

def Literal92 (e p : Int) (d : Datos92) : Prop :=
  let h46 := p - 1
  let h47 := 2 * h46
  let h48 := e + h47
  let h49 := 1 + h48
  let h50 := d.z0 * d.z0
  let h51 := h49 * h49
  let h52 := h51 - 1
  let h53 := d.z1 * d.z1
  let h54 := h52 * h53
  let h55 := 1 + h54
  let h56 := d.z2 * h48
  let h57 := d.z0 * 2
  let h58 := h50 - 1
  let h59 := d.z4 * d.z4
  let h60 := d.z3 * d.z3
  let h61 := h58 * h59
  let h62 := 1 + h61
  let h63 := d.z6 * d.z6
  let h64 := d.z5 * d.z5
  let h65 := h58 * h63
  let h66 := 1 + h65
  let h67 := d.z7 * d.z7
  let h68 := h67 - 1
  let h69 := d.z9 * d.z9
  let h70 := d.z8 * d.z8
  let h71 := h68 * h69
  let h72 := 1 + h71
  let h73 := d.z10 * h59
  let h74 := d.z11 * d.z5
  let h75 := d.z0 + h74
  let h76 := d.z12 * d.z4
  let h77 := 1 + h76
  let h78 := d.z13 * d.z5
  let h79 := d.z4 + h78
  let h80 := d.z14 * d.z4
  let h81 := h48 + h80
  let h82 := d.z4 - h48
  let h83 := 1 + h82
  let h84 := d.z4 + h57
  let h85 := d.z4 + h84
  let h86 := h57 * h85
  let h87 := h86 - 1
  let h88 := h84 * h84
  let h89 := h88 - 1
  let h90 := d.z17 * d.z17
  let h91 := d.z16 * d.z16
  let h92 := h89 * h90
  let h93 := 1 + h92
  let h94 := d.z19 * d.z19
  let h95 := d.z18 * d.z18
  let h96 := h89 * h94
  let h97 := 1 + h96
  let h98 := d.z20 * d.z20
  let h99 := h98 - 1
  let h100 := d.z22 * d.z22
  let h101 := d.z21 * d.z21
  let h102 := h99 * h100
  let h103 := 1 + h102
  let h104 := d.z23 * h90
  let h105 := d.z24 * d.z18
  let h106 := h84 + h105
  let h107 := d.z25 * d.z17
  let h108 := 1 + h107
  let h109 := d.z26 * d.z18
  let h110 := d.z17 + h109
  let h111 := d.z27 * d.z17
  let h112 := e + h111
  let h113 := d.z17 - e
  let h114 := 1 + h113
  let h115 := d.z17 * d.z4
  let h116 := d.z16 - h115
  let h117 := d.z30 - d.z31
  let h118 := h87 * h117
  let h119 := d.z29 + h118
  let h120 := h87 - d.z29
  let h121 := d.z33 * 2
  let h122 := h121 - 1
  let h123 := d.z4 * h57
  let h124 := d.z29 * h122
  let h125 := h123 - h124
  let h126 := 2 * h125
  let h127 := d.z29 - h126
  let h128 := d.z29 + h126
  let h129 := 2 * h57
  let h130 := h129 - 5
  let h131 := 2 - d.z0
  let h132 := d.z4 * h131
  let h133 := d.z3 + h132
  let h134 := d.z37 - d.z38
  let h135 := h130 * h134
  let h136 := d.z36 + h135
  let h137 := h130 - d.z36
  Dominio92 d ∧ h50=h55 ∧ d.z1=h56 ∧ h60=h62 ∧ h64=h66 ∧ h70=h72 ∧ d.z6=h73 ∧ d.z7=h75 ∧ d.z7=h77 ∧ d.z9=h79 ∧ d.z9=h81 ∧ d.z15=h83 ∧ h91=h93 ∧ h95=h97 ∧ h101=h103 ∧ d.z19=h104 ∧ d.z20=h106 ∧ d.z20=h108 ∧ d.z22=h110 ∧ d.z22=h112 ∧ d.z28=h114 ∧ h116=h119 ∧ h120=d.z32 ∧ h127=d.z34 ∧ h128=d.z35 ∧ h133=h136 ∧ h137=d.z39

def fis0 (e p : Int) (d : Datos92) : Prop := (d.z0 * d.z0)=(1 + ((((1 + (e + (2 * (p - 1)))) * (1 + (e + (2 * (p - 1))))) - 1) * (d.z1 * d.z1)))
def can0 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z0*d.z0=D ((m:Int)+1)*d.z1*d.z1+1
theorem normal0 (a b : Nat) (d : Datos92) :
    fis0 ((a:Int)+1) ((b:Int)+1) d ↔ can0 a b d := by
  unfold fis0 can0
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis1 (e p : Int) (d : Datos92) : Prop := d.z1=(d.z2 * (e + (2 * (p - 1))))
def can1 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z1=(m:Int)*d.z2
theorem normal1 (a b : Nat) (d : Datos92) :
    fis1 ((a:Int)+1) ((b:Int)+1) d ↔ can1 a b d := by
  unfold fis1 can1
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis2 (e p : Int) (d : Datos92) : Prop := (d.z3 * d.z3)=(1 + (((d.z0 * d.z0) - 1) * (d.z4 * d.z4)))
def can2 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z3*d.z3=D (d.z0)*d.z4*d.z4+1
theorem normal2 (a b : Nat) (d : Datos92) :
    fis2 ((a:Int)+1) ((b:Int)+1) d ↔ can2 a b d := by
  unfold fis2 can2
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis3 (e p : Int) (d : Datos92) : Prop := (d.z5 * d.z5)=(1 + (((d.z0 * d.z0) - 1) * (d.z6 * d.z6)))
def can3 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z5*d.z5=D (d.z0)*d.z6*d.z6+1
theorem normal3 (a b : Nat) (d : Datos92) :
    fis3 ((a:Int)+1) ((b:Int)+1) d ↔ can3 a b d := by
  unfold fis3 can3
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis4 (e p : Int) (d : Datos92) : Prop := (d.z8 * d.z8)=(1 + (((d.z7 * d.z7) - 1) * (d.z9 * d.z9)))
def can4 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z8*d.z8=D d.z7*d.z9*d.z9+1
theorem normal4 (a b : Nat) (d : Datos92) :
    fis4 ((a:Int)+1) ((b:Int)+1) d ↔ can4 a b d := by
  unfold fis4 can4
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis5 (e p : Int) (d : Datos92) : Prop := d.z6=(d.z10 * (d.z4 * d.z4))
def can5 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z6=d.z4*d.z4*d.z10
theorem normal5 (a b : Nat) (d : Datos92) :
    fis5 ((a:Int)+1) ((b:Int)+1) d ↔ can5 a b d := by
  unfold fis5 can5
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis6 (e p : Int) (d : Datos92) : Prop := d.z7=(d.z0 + (d.z11 * d.z5))
def can6 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z7=(d.z0)+d.z5*d.z11
theorem normal6 (a b : Nat) (d : Datos92) :
    fis6 ((a:Int)+1) ((b:Int)+1) d ↔ can6 a b d := by
  unfold fis6 can6
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis7 (e p : Int) (d : Datos92) : Prop := d.z7=(1 + (d.z12 * d.z4))
def can7 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z7=1+d.z4*d.z12
theorem normal7 (a b : Nat) (d : Datos92) :
    fis7 ((a:Int)+1) ((b:Int)+1) d ↔ can7 a b d := by
  unfold fis7 can7
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis8 (e p : Int) (d : Datos92) : Prop := d.z9=(d.z4 + (d.z13 * d.z5))
def can8 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z9=d.z4+d.z5*d.z13
theorem normal8 (a b : Nat) (d : Datos92) :
    fis8 ((a:Int)+1) ((b:Int)+1) d ↔ can8 a b d := by
  unfold fis8 can8
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis9 (e p : Int) (d : Datos92) : Prop := d.z9=((e + (2 * (p - 1))) + (d.z14 * d.z4))
def can9 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z9=(m:Int)+d.z4*d.z14
theorem normal9 (a b : Nat) (d : Datos92) :
    fis9 ((a:Int)+1) ((b:Int)+1) d ↔ can9 a b d := by
  unfold fis9 can9
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis10 (e p : Int) (d : Datos92) : Prop := d.z15=(1 + (d.z4 - (e + (2 * (p - 1)))))
def can10 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z15=d.z4-(m:Int)+1
theorem normal10 (a b : Nat) (d : Datos92) :
    fis10 ((a:Int)+1) ((b:Int)+1) d ↔ can10 a b d := by
  unfold fis10 can10
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis11 (e p : Int) (d : Datos92) : Prop := (d.z16 * d.z16)=(1 + ((((d.z4 + (d.z0 * 2)) * (d.z4 + (d.z0 * 2))) - 1) * (d.z17 * d.z17)))
def can11 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z16*d.z16=D (A)*d.z17*d.z17+1
theorem normal11 (a b : Nat) (d : Datos92) :
    fis11 ((a:Int)+1) ((b:Int)+1) d ↔ can11 a b d := by
  unfold fis11 can11
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis12 (e p : Int) (d : Datos92) : Prop := (d.z18 * d.z18)=(1 + ((((d.z4 + (d.z0 * 2)) * (d.z4 + (d.z0 * 2))) - 1) * (d.z19 * d.z19)))
def can12 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z18*d.z18=D (A)*d.z19*d.z19+1
theorem normal12 (a b : Nat) (d : Datos92) :
    fis12 ((a:Int)+1) ((b:Int)+1) d ↔ can12 a b d := by
  unfold fis12 can12
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis13 (e p : Int) (d : Datos92) : Prop := (d.z21 * d.z21)=(1 + (((d.z20 * d.z20) - 1) * (d.z22 * d.z22)))
def can13 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z21*d.z21=D d.z20*d.z22*d.z22+1
theorem normal13 (a b : Nat) (d : Datos92) :
    fis13 ((a:Int)+1) ((b:Int)+1) d ↔ can13 a b d := by
  unfold fis13 can13
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis14 (e p : Int) (d : Datos92) : Prop := d.z19=(d.z23 * (d.z17 * d.z17))
def can14 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z19=d.z17*d.z17*d.z23
theorem normal14 (a b : Nat) (d : Datos92) :
    fis14 ((a:Int)+1) ((b:Int)+1) d ↔ can14 a b d := by
  unfold fis14 can14
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis15 (e p : Int) (d : Datos92) : Prop := d.z20=((d.z4 + (d.z0 * 2)) + (d.z24 * d.z18))
def can15 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z20=(A)+d.z18*d.z24
theorem normal15 (a b : Nat) (d : Datos92) :
    fis15 ((a:Int)+1) ((b:Int)+1) d ↔ can15 a b d := by
  unfold fis15 can15
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis16 (e p : Int) (d : Datos92) : Prop := d.z20=(1 + (d.z25 * d.z17))
def can16 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z20=1+d.z17*d.z25
theorem normal16 (a b : Nat) (d : Datos92) :
    fis16 ((a:Int)+1) ((b:Int)+1) d ↔ can16 a b d := by
  unfold fis16 can16
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis17 (e p : Int) (d : Datos92) : Prop := d.z22=(d.z17 + (d.z26 * d.z18))
def can17 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z22=d.z17+d.z18*d.z26
theorem normal17 (a b : Nat) (d : Datos92) :
    fis17 ((a:Int)+1) ((b:Int)+1) d ↔ can17 a b d := by
  unfold fis17 can17
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis18 (e p : Int) (d : Datos92) : Prop := d.z22=(e + (d.z27 * d.z17))
def can18 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z22=(n:Int)+d.z17*d.z27
theorem normal18 (a b : Nat) (d : Datos92) :
    fis18 ((a:Int)+1) ((b:Int)+1) d ↔ can18 a b d := by
  unfold fis18 can18
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis19 (e p : Int) (d : Datos92) : Prop := d.z28=(1 + (d.z17 - e))
def can19 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z28=d.z17-(n:Int)+1
theorem normal19 (a b : Nat) (d : Datos92) :
    fis19 ((a:Int)+1) ((b:Int)+1) d ↔ can19 a b d := by
  unfold fis19 can19
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis20 (e p : Int) (d : Datos92) : Prop := (d.z16 - (d.z17 * d.z4))=(d.z29 + ((((d.z0 * 2) * (d.z4 + (d.z4 + (d.z0 * 2)))) - 1) * (d.z30 - d.z31)))
def can20 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z16-d.z4*d.z17=M1*(d.z30-d.z31)+d.z29
theorem normal20 (a b : Nat) (d : Datos92) :
    fis20 ((a:Int)+1) ((b:Int)+1) d ↔ can20 a b d := by
  unfold fis20 can20
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis21 (e p : Int) (d : Datos92) : Prop := ((((d.z0 * 2) * (d.z4 + (d.z4 + (d.z0 * 2)))) - 1) - d.z29)=d.z32
def can21 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z32=M1-d.z29
theorem normal21 (a b : Nat) (d : Datos92) :
    fis21 ((a:Int)+1) ((b:Int)+1) d ↔ can21 a b d := by
  unfold fis21 can21
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis22 (e p : Int) (d : Datos92) : Prop := (d.z29 - (2 * ((d.z4 * (d.z0 * 2)) - (d.z29 * ((d.z33 * 2) - 1)))))=d.z34
def can22 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z34=d.z29-2*(B*d.z4-d.z29*(2*d.z33-1))
theorem normal22 (a b : Nat) (d : Datos92) :
    fis22 ((a:Int)+1) ((b:Int)+1) d ↔ can22 a b d := by
  unfold fis22 can22
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis23 (e p : Int) (d : Datos92) : Prop := (d.z29 + (2 * ((d.z4 * (d.z0 * 2)) - (d.z29 * ((d.z33 * 2) - 1)))))=d.z35
def can23 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z35=d.z29+2*(B*d.z4-d.z29*(2*d.z33-1))
theorem normal23 (a b : Nat) (d : Datos92) :
    fis23 ((a:Int)+1) ((b:Int)+1) d ↔ can23 a b d := by
  unfold fis23 can23
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis24 (e p : Int) (d : Datos92) : Prop := (d.z3 + (d.z4 * (2 - d.z0)))=(d.z36 + (((2 * (d.z0 * 2)) - 5) * (d.z37 - d.z38)))
def can24 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z3+(2-d.z0)*d.z4=M2*(d.z37-d.z38)+d.z36
theorem normal24 (a b : Nat) (d : Datos92) :
    fis24 ((a:Int)+1) ((b:Int)+1) d ↔ can24 a b d := by
  unfold fis24 can24
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def fis25 (e p : Int) (d : Datos92) : Prop := (((2 * (d.z0 * 2)) - 5) - d.z36)=d.z39
def can25 (a b : Nat) (d : Datos92) : Prop :=
  let m := a+2*b+1
  let n := a+1
  let B := 2*d.z0
  let A := d.z4+B
  let M1 := B*(A+d.z4)-1
  let M2 := 4*d.z0-5
  d.z39=M2-d.z36
theorem normal25 (a b : Nat) (d : Datos92) :
    fis25 ((a:Int)+1) ((b:Int)+1) d ↔ can25 a b d := by
  unfold fis25 can25
  dsimp only
  try simp only [D, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
  all_goals grind

def Canon92 (a b : Nat) (d : Datos92) : Prop :=
  Dominio92 d ∧ can0 a b d ∧ can1 a b d ∧ can2 a b d ∧ can3 a b d ∧ can4 a b d ∧ can5 a b d ∧ can6 a b d ∧ can7 a b d ∧ can8 a b d ∧ can9 a b d ∧ can10 a b d ∧ can11 a b d ∧ can12 a b d ∧ can13 a b d ∧ can14 a b d ∧ can15 a b d ∧ can16 a b d ∧ can17 a b d ∧ can18 a b d ∧ can19 a b d ∧ can20 a b d ∧ can21 a b d ∧ can22 a b d ∧ can23 a b d ∧ can24 a b d ∧ can25 a b d

theorem literal_canon (a b : Nat) (d : Datos92) :
    Literal92 ((a:Int)+1) ((b:Int)+1) d ↔ Canon92 a b d := by
  change (Dominio92 d ∧ fis0 ((a:Int)+1) ((b:Int)+1) d ∧ fis1 ((a:Int)+1) ((b:Int)+1) d ∧ fis2 ((a:Int)+1) ((b:Int)+1) d ∧ fis3 ((a:Int)+1) ((b:Int)+1) d ∧ fis4 ((a:Int)+1) ((b:Int)+1) d ∧ fis5 ((a:Int)+1) ((b:Int)+1) d ∧ fis6 ((a:Int)+1) ((b:Int)+1) d ∧ fis7 ((a:Int)+1) ((b:Int)+1) d ∧ fis8 ((a:Int)+1) ((b:Int)+1) d ∧ fis9 ((a:Int)+1) ((b:Int)+1) d ∧ fis10 ((a:Int)+1) ((b:Int)+1) d ∧ fis11 ((a:Int)+1) ((b:Int)+1) d ∧ fis12 ((a:Int)+1) ((b:Int)+1) d ∧ fis13 ((a:Int)+1) ((b:Int)+1) d ∧ fis14 ((a:Int)+1) ((b:Int)+1) d ∧ fis15 ((a:Int)+1) ((b:Int)+1) d ∧ fis16 ((a:Int)+1) ((b:Int)+1) d ∧ fis17 ((a:Int)+1) ((b:Int)+1) d ∧ fis18 ((a:Int)+1) ((b:Int)+1) d ∧ fis19 ((a:Int)+1) ((b:Int)+1) d ∧ fis20 ((a:Int)+1) ((b:Int)+1) d ∧ fis21 ((a:Int)+1) ((b:Int)+1) d ∧ fis22 ((a:Int)+1) ((b:Int)+1) d ∧ fis23 ((a:Int)+1) ((b:Int)+1) d ∧ fis24 ((a:Int)+1) ((b:Int)+1) d ∧ fis25 ((a:Int)+1) ((b:Int)+1) d) ↔ _
  unfold Canon92
  rw [normal0,normal1,normal2,normal3,normal4,normal5,normal6,normal7,normal8,normal9,normal10,normal11,normal12,normal13,normal14,normal15,normal16,normal17,normal18,normal19,normal20,normal21,normal22,normal23,normal24,normal25]

theorem existencia_literal (a b : Nat) (O : Int) :
    (∃ d : Datos92, Literal92 ((a:Int)+1) ((b:Int)+1) d ∧ d.z36=O) ↔ Puertas92 a b O := by
  constructor
  · rintro ⟨d,hl,rfl⟩
    obtain ⟨hd,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25⟩ := (literal_canon a b d).mp hl
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39⟩ := hd
    refine ⟨d.z0,d.z1,d.z2,d.z3,d.z4,d.z16,d.z17,d.z29,
      ⟨p0,p1,p2,e0,e1⟩,p3,p4,p16,p17,?_,?_,?_,?_,?_⟩
    · exact ⟨⟨d.z5,d.z6,d.z7,d.z8,d.z9,d.z10,d.z11,d.z12,d.z13,d.z14,d.z15,⟨p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩⟩
    · exact ⟨⟨d.z18,d.z19,d.z20,d.z21,d.z22,d.z23,d.z24,d.z25,d.z26,d.z27,d.z28,⟨p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩⟩
    · exact ⟨d.z30,d.z31,d.z32,p30,p31,p32,p29,e20,e21⟩
    · exact ⟨d.z33,d.z34,d.z35,p33,p34,p35,e22,e23⟩
    · exact ⟨d.z37,d.z38,d.z39,p37,p38,p39,p36,e24,e25⟩
  · rintro ⟨v0,v1,v2,v3,v4,v16,v17,v29,⟨p0,p1,p2,e0,e1⟩,p3,p4,p16,p17,⟨i1⟩,⟨i2⟩,
      ⟨v30,v31,v32,p30,p31,p32,p29,e20,e21⟩,⟨v33,v34,v35,p33,p34,p35,e22,e23⟩,
      ⟨v37,v38,v39,p37,p38,p39,p36,e24,e25⟩⟩
    obtain ⟨v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,⟨p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := i1
    obtain ⟨v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,⟨p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩,e11,e12,e13,e14,e15,e16,e17,e18,e19⟩ := i2
    let d : Datos92 := ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23,v24,v25,v26,v27,v28,v29,v30,v31,v32,v33,v34,v35,O,v37,v38,v39⟩
    refine ⟨d,(literal_canon a b d).mpr ?_,rfl⟩
    exact ⟨⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39⟩,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25⟩

theorem literal92_iff (a b : Nat) (O : Int) :
    (∃ d : Datos92, Literal92 ((a:Int)+1) ((b:Int)+1) d ∧ d.z36=O) ↔
    a &&& b=0 ∧ O=(2:Int)^(a+2*b+1) :=
  (existencia_literal a b O).trans (puertas92_iff a b O)

#print axioms literal92_iff

end H100.H2B
