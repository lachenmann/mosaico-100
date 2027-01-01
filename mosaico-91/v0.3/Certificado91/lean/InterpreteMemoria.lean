import Std

namespace H100.InterpreteMemoria

-- Pila de longitud variable, con lectura de ceros fuera de su extremo.
def mete : Nat → Nat → Nat
  | 0, s => 2*s+1
  | v+1, s => 2*mete v s

theorem metePos (v s : Nat) : 0 < mete v s := by
  induction v with
  | zero => simp [mete]
  | succ v ih => simp [mete]; omega

theorem meteFormula (v s : Nat) : mete v s = 2^v*(2*s+1) := by
  induction v with
  | zero => simp [mete]
  | succ v ih =>
    rw [mete,ih,Nat.pow_succ]
    ac_rfl

def saca (s : Nat) : Nat × Nat :=
  if h : s = 0 then (0,0)
  else if s%2 = 1 then (0,s/2)
  else
    let z := saca (s/2)
    (z.1+1,z.2)
termination_by s
decreasing_by omega

theorem sacaCero : saca 0 = (0,0) := by rw [saca]; simp

theorem sacaMete (v s : Nat) : saca (mete v s) = (v,s) := by
  induction v with
  | zero =>
    rw [mete,saca]
    have hd : (2*s+1)/2 = s := by omega
    have h2 : (2*s+1)%2 = 1 := by omega
    simp [hd,h2]
  | succ v ih =>
    rw [mete,saca]
    have hn := metePos v s
    have h1 : 2*mete v s ≠ 0 := by omega
    simp [h1, ih]

def lee (s : Nat) : Nat → Nat
  | 0 => (saca s).1
  | i+1 => lee (saca s).2 i

def escribe (s : Nat) : Nat → Nat → Nat
  | 0, v => mete v (saca s).2
  | i+1, v => mete (saca s).1 (escribe (saca s).2 i v)

theorem memoriaInicial (i : Nat) : lee 0 i = 0 := by
  induction i with
  | zero => simp [lee,sacaCero]
  | succ i ih => simpa [lee,sacaCero] using ih

theorem lecturaTrasEscritura (s i j v : Nat) :
    lee (escribe s i v) j = if j = i then v else lee s j := by
  induction i generalizing s j with
  | zero =>
    cases j <;> simp [escribe,lee,sacaMete]
  | succ i ih =>
    cases j <;> simp [escribe,lee,sacaMete,ih]

/- La pila auxiliar codifica el prefijo en orden inverso. Las tres funciones
   modelan por separado el descenso de 85, el empuje de 116 y el retorno de 117.
   El contador lógico k mantiene explícita la longitud de ese prefijo. -/
def baja (s pre : Nat) : Nat → Nat × Nat
  | 0 => (s,pre)
  | i+1 => baja (saca s).2 (mete (saca s).1 pre) i

def devuelve (s pre : Nat) : Nat → Nat × Nat
  | 0 => (s,pre)
  | i+1 => devuelve (mete (saca pre).1 s) (saca pre).2 i

theorem devuelveUltimo (s pre i : Nat) :
    devuelve s pre (i+1) =
    let q := devuelve s pre i
    (mete (saca q.2).1 q.1,(saca q.2).2) := by
  induction i generalizing s pre with
  | zero => rfl
  | succ i ih => exact ih _ _

theorem apuntado (s pre i : Nat) :
    (saca (baja s pre i).1).1 = lee s i := by
  induction i generalizing s pre with
  | zero => rfl
  | succ i ih => exact ih _ _

theorem restauraTrasEscritura (s pre i v : Nat) :
    let q := baja s pre i
    devuelve (mete v (saca q.1).2) q.2 i = (escribe s i v,pre) := by
  induction i generalizing s pre with
  | zero => rfl
  | succ i ih =>
    simp only [baja, devuelveUltimo,ih,sacaMete,escribe]

-- La prueba cero de PC 117 encuentra el fin exactamente tras i restituciones.
inductive Longitud : Nat → Nat → Prop where
  | vacia : Longitud 0 0
  | cons {s k} (v : Nat) : Longitud s k → Longitud (mete v s) (k+1)

theorem largaPos {s k : Nat} (h : Longitud s (k+1)) : 0 < s := by
  cases h with
  | cons v => exact metePos v _

theorem largoBaja (s pre i k : Nat) (h : Longitud pre k) :
    Longitud (baja s pre i).2 (k+i) := by
  induction i generalizing s pre k with
  | zero => exact h
  | succ i ih =>
    simpa [baja,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (saca s).2 (mete (saca s).1 pre) (k+1) (.cons _ h)

theorem longitudCero {s : Nat} (h : Longitud s 0) : s = 0 := by cases h; rfl

theorem desencola {s k : Nat} (h : Longitud s (k+1)) :
    Longitud (saca s).2 k := by
  cases h with
  | cons v ht => simpa [sacaMete] using ht

#print axioms sacaMete
#print axioms lecturaTrasEscritura
#print axioms apuntado
#print axioms restauraTrasEscritura
#print axioms largoBaja
#print axioms desencola

end H100.InterpreteMemoria
