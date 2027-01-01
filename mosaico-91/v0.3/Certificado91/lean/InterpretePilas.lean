import Interprete
import InterpreteMemoria

namespace H100.InterpretePilas

open H100.Interprete
open H100.InterpreteMemoria

inductive Pila where
  | mem
  | prefijo

def reg : Pila → Nat | .mem => 39 | .prefijo => 36
def metePC : Pila → Nat | .mem => 155 | .prefijo => 184
def sacaPC : Pila → Nat | .mem => 171 | .prefijo => 199
def dupPC (t : Pila) (itera : Bool) := metePC t + (if itera then 7 else 0)

-- Pila, valor, auxiliar de doble, auxiliar de mitad, bit. Marco ajeno arbitrario.
def banco (t : Pila) (b : Banco) (s v d a bit : Nat) : Banco := fun i =>
  if i = reg t then s else if i = 32 then v else if i = 5 then d
  else if i = 3 then a else if i = 4 then bit else b i

@[simp] private theorem leeS (t : Pila) (b : Banco) (s v d a bit : Nat) :
    banco t b s v d a bit (reg t) = s := by cases t <;> rfl
@[simp] private theorem ponS (t : Pila) (b : Banco) (s v d a bit n : Nat) :
    pon (banco t b s v d a bit) (reg t) n = banco t b n v d a bit := by
  funext i
  by_cases h : i = (reg t) <;> cases t <;> simp_all [pon,banco,reg]

@[simp] private theorem leeV (t : Pila) (b : Banco) (s v d a bit : Nat) :
    banco t b s v d a bit 32 = v := by cases t <;> rfl
@[simp] private theorem ponV (t : Pila) (b : Banco) (s v d a bit n : Nat) :
    pon (banco t b s v d a bit) 32 n = banco t b s n d a bit := by
  funext i
  by_cases h : i = 32 <;> cases t <;> simp_all [pon,banco,reg]

@[simp] private theorem leeD (t : Pila) (b : Banco) (s v d a bit : Nat) :
    banco t b s v d a bit 5 = d := by cases t <;> rfl
@[simp] private theorem ponD (t : Pila) (b : Banco) (s v d a bit n : Nat) :
    pon (banco t b s v d a bit) 5 n = banco t b s v n a bit := by
  funext i
  by_cases h : i = 5 <;> cases t <;> simp_all [pon,banco,reg]

@[simp] private theorem leeA (t : Pila) (b : Banco) (s v d a bit : Nat) :
    banco t b s v d a bit 3 = a := by cases t <;> rfl
@[simp] private theorem ponA (t : Pila) (b : Banco) (s v d a bit n : Nat) :
    pon (banco t b s v d a bit) 3 n = banco t b s v d n bit := by
  funext i
  by_cases h : i = 3 <;> cases t <;> simp_all [pon,banco,reg]

@[simp] private theorem leeBit (t : Pila) (b : Banco) (s v d a bit : Nat) :
    banco t b s v d a bit 4 = bit := by cases t <;> rfl
@[simp] private theorem ponBit (t : Pila) (b : Banco) (s v d a bit n : Nat) :
    pon (banco t b s v d a bit) 4 n = banco t b s v d a n := by
  funext i
  by_cases h : i = 4 <;> cases t <;> simp_all [pon,banco,reg]
private theorem d0 (t : Pila) (z : Bool) : programa (dupPC t z+0) = some (.dec (reg t) (dupPC t z+3) (dupPC t z+1)) := by cases t <;> cases z <;> rfl
private theorem d1 (t : Pila) (z : Bool) : programa (dupPC t z+1) = some (.inc 5 (dupPC t z+2)) := by cases t <;> cases z <;> rfl
private theorem d2 (t : Pila) (z : Bool) : programa (dupPC t z+2) = some (.inc 5 (dupPC t z+0)) := by cases t <;> cases z <;> rfl
private theorem d3 (t : Pila) (z : Bool) : programa (dupPC t z+3) = some (.dec 5 (dupPC t z+5) (dupPC t z+4)) := by cases t <;> cases z <;> rfl
private theorem d4 (t : Pila) (z : Bool) : programa (dupPC t z+4) = some (.inc (reg t) (dupPC t z+3)) := by cases t <;> cases z <;> rfl
private theorem m5 (t : Pila) : programa (metePC t+5) = some (.inc (reg t) (metePC t+6)) := by cases t <;> rfl
private theorem m6 (t : Pila) : programa (metePC t+6) = some (.dec 32 (metePC t+13) (metePC t+7)) := by cases t <;> rfl
private theorem m12 (t : Pila) : programa (metePC t+12) = some (.salta (metePC t+6)) := by cases t <;> rfl
private theorem q0 (t : Pila) : programa (sacaPC t+0) = some (.dec (reg t) (sacaPC t+10) (sacaPC t+1)) := by cases t <;> rfl
private theorem q1 (t : Pila) : programa (sacaPC t+1) = some (.inc (reg t) (sacaPC t+2)) := by cases t <;> rfl
private theorem q2 (t : Pila) : programa (sacaPC t+2) = some (.dec (reg t) (sacaPC t+6) (sacaPC t+3)) := by cases t <;> rfl
private theorem q3 (t : Pila) : programa (sacaPC t+3) = some (.dec (reg t) (sacaPC t+5) (sacaPC t+4)) := by cases t <;> rfl
private theorem q4 (t : Pila) : programa (sacaPC t+4) = some (.inc 3 (sacaPC t+2)) := by cases t <;> rfl
private theorem q5 (t : Pila) : programa (sacaPC t+5) = some (.inc 4 (sacaPC t+6)) := by cases t <;> rfl
private theorem q6 (t : Pila) : programa (sacaPC t+6) = some (.dec 3 (sacaPC t+8) (sacaPC t+7)) := by cases t <;> rfl
private theorem q7 (t : Pila) : programa (sacaPC t+7) = some (.inc (reg t) (sacaPC t+6)) := by cases t <;> rfl
private theorem q8 (t : Pila) : programa (sacaPC t+8) = some (.dec 4 (sacaPC t+9) (sacaPC t+10)) := by cases t <;> rfl
private theorem q9 (t : Pila) : programa (sacaPC t+9) = some (.inc 32 (sacaPC t+2)) := by cases t <;> rfl


local macro "incR " f:term : tactic => `(tactic|
  (refine Llega.mas (Paso.inc $f) ?_; simp only [leeS,leeV,leeD,leeA,leeBit,ponS,ponV,ponD,ponA,ponBit]))
local macro "posR " f:term " con " n:term : tactic => `(tactic|
  (refine Llega.mas (Paso.pos (v := $n) $f (by simp)) ?_;
   simp only [leeS,leeV,leeD,leeA,leeBit,ponS,ponV,ponD,ponA,ponBit]))
local macro "ceroR " f:term : tactic => `(tactic|
  refine Llega.mas (Paso.cero $f (by simp)) ?_)

private theorem mueveD (t : Pila) (z : Bool) (b : Banco) (s v d a bit : Nat) :
    Llega ⟨dupPC t z + 3,banco t b s v d a bit⟩ ⟨dupPC t z + 5,banco t b (s+d) v 0 a bit⟩ := by
  induction d generalizing s with
  | zero => ceroR (d3 t z); exact .id _
  | succ d ih =>
    posR (d3 t z) con d
    incR (d4 t z)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (s+1)

private theorem duplica (t : Pila) (z : Bool) (b : Banco) (s v d a bit : Nat) :
    Llega ⟨dupPC t z,banco t b s v d a bit⟩
          ⟨dupPC t z + 5,banco t b (d+2*s) v 0 a bit⟩ := by
  induction s generalizing d with
  | zero => ceroR (d0 t z); simpa using mueveD t z b 0 v d a bit
  | succ s ih =>
    posR (d0 t z) con s
    incR (d1 t z)
    incR (d2 t z)
    have ha : d+1+1+2*s = d+2*(s+1) := by omega
    simpa only [ha,Nat.add_zero] using ih (d+1+1)

private theorem meteCeros (t : Pila) (b : Banco) (s v a bit : Nat) :
    Llega ⟨metePC t + 6,banco t b s v 0 a bit⟩
          ⟨metePC t + 13,banco t b (2^v*s) 0 0 a bit⟩ := by
  induction v generalizing s with
  | zero => ceroR (m6 t); simpa using (Llega.id ⟨metePC t+13,banco t b s 0 0 a bit⟩)
  | succ v ih =>
    posR (m6 t) con v
    have hd := duplica t true b s v 0 a bit
    simp only [dupPC,↓reduceIte,Nat.zero_add] at hd
    apply hd.trans
    refine Llega.mas (Paso.salta (m12 t)) ?_
    have heq : 2^v*(2*s) = 2^(v+1)*s := by rw [Nat.pow_succ]; ac_rfl
    simpa only [heq] using ih (2*s)

theorem meteLiteral (t : Pila) (b : Banco) (s v a bit : Nat) :
    Llega ⟨metePC t,banco t b s v 0 a bit⟩
          ⟨metePC t+13,banco t b (mete v s) 0 0 a bit⟩ := by
  have hd := duplica t false b s v 0 a bit
  simp only [dupPC,Nat.zero_add] at hd
  apply hd.trans
  incR (m5 t)
  simpa only [meteFormula] using meteCeros t b (2*s+1) v a bit

private theorem mueveA (t : Pila) (b : Banco) (s v d a bit : Nat) :
    Llega ⟨sacaPC t+6,banco t b s v d a bit⟩ ⟨sacaPC t+8,banco t b (s+a) v d 0 bit⟩ := by
  induction a generalizing s with
  | zero => ceroR (q6 t); exact .id _
  | succ a ih =>
    posR (q6 t) con a
    incR (q7 t)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (s+1)

private theorem divide (t : Pila) (b : Banco) (s v d a bit : Nat) :
    Llega ⟨sacaPC t+2,banco t b s v d a bit⟩
          ⟨sacaPC t+8,banco t b (a+s/2) v d 0 (bit+s%2)⟩ := by
  induction s using Nat.strongRecOn generalizing a with
  | ind s ih =>
    match s with
    | 0 =>
      ceroR (q2 t)
      simpa using mueveA t b 0 v d a bit
    | 1 =>
      posR (q2 t) con 0
      ceroR (q3 t)
      incR (q5 t)
      simpa using mueveA t b 0 v d a (bit+1)
    | s+2 =>
      posR (q2 t) con (s+1)
      posR (q3 t) con s
      incR (q4 t)
      have h1 : a+1+s/2 = a+(s+2)/2 := by omega
      have h2 : s%2=(s+2)%2 := by omega
      simpa only [h1,← h2] using ih s (by omega) (a+1)

private theorem sacaDesdeBit (t : Pila) (b : Banco) (s v d : Nat) (hs : 0<s) :
    Llega ⟨sacaPC t+2,banco t b s v d 0 0⟩
          ⟨sacaPC t+10,banco t b (saca s).2 (v+(saca s).1) d 0 0⟩ := by
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    have h := divide t b s v d 0 0
    simp only [Nat.zero_add] at h
    apply h.trans
    by_cases impar : s%2=1
    · rw [impar]
      posR (q8 t) con 0
      have he : saca s = (0,s/2) := by rw [saca]; simp [Nat.ne_of_gt hs,impar]
      simp only [he,Nat.add_zero]
      exact .id _
    · have par : s%2=0 := by omega
      rw [par]
      ceroR (q8 t)
      incR (q9 t)
      have he : saca s = ((saca (s/2)).1+1,(saca (s/2)).2) := by
        rw [saca]; simp [Nat.ne_of_gt hs,impar]
      rw [he]
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (s/2) (by omega) (v+1) (by omega)

theorem sacaLiteral (t : Pila) (b : Banco) (s v d : Nat) :
    Llega ⟨sacaPC t,banco t b s v d 0 0⟩
          ⟨sacaPC t+10,banco t b (saca s).2 (v+(saca s).1) d 0 0⟩ := by
  cases s with
  | zero => ceroR (q0 t); simp only [sacaCero,Nat.add_zero]; exact .id _
  | succ s =>
    posR (q0 t) con s
    incR (q1 t)
    exact sacaDesdeBit t b (s+1) v d (by omega)

theorem sacaTrasMeteLiteral (t : Pila) (b : Banco) (s v : Nat) :
    Llega ⟨metePC t,banco t b s v 0 0 0⟩ ⟨metePC t+13,banco t b (mete v s) 0 0 0 0⟩ ∧
    Llega ⟨sacaPC t,banco t b (mete v s) 0 0 0 0⟩ ⟨sacaPC t+10,banco t b s v 0 0 0⟩ := by
  exact ⟨meteLiteral t b s v 0 0,by simpa [sacaMete] using sacaLiteral t b (mete v s) 0 0⟩

#print axioms meteLiteral
#print axioms sacaLiteral
#print axioms sacaTrasMeteLiteral

end H100.InterpretePilas
