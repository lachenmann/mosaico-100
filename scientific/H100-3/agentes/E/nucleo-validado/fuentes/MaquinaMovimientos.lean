import MaquinaBanco

namespace H12.Maquina
open H100.Interprete

theorem mover5 (s : Registros) (x y : Nat) :
    R 5 {s with r3:=x, r0:=y} 7 {s with r3:=0, r0:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila5; exact .id _
  | succ x ih =>
    avanzaP fila5 con x
    avanzaI fila6
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover12 (s : Registros) (x y : Nat) :
    R 12 {s with r5:=x, r2:=y} 14 {s with r5:=0, r2:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila12; exact .id _
  | succ x ih =>
    avanzaP fila12 con x
    avanzaI fila13
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover17 (s : Registros) (x y : Nat) :
    R 17 {s with r2:=x, r6:=y} 19 {s with r2:=0, r6:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila17; exact .id _
  | succ x ih =>
    avanzaP fila17 con x
    avanzaI fila18
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover20 (s : Registros) (x y : Nat) :
    R 20 {s with r8:=x, r9:=y} 22 {s with r8:=0, r9:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila20; exact .id _
  | succ x ih =>
    avanzaP fila20 con x
    avanzaI fila21
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover24 (s : Registros) (x y : Nat) :
    R 24 {s with r6:=x, r10:=y} 26 {s with r6:=0, r10:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila24; exact .id _
  | succ x ih =>
    avanzaP fila24 con x
    avanzaI fila25
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover30 (s : Registros) (x y : Nat) :
    R 30 {s with r12:=x, r10:=y} 32 {s with r12:=0, r10:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila30; exact .id _
  | succ x ih =>
    avanzaP fila30 con x
    avanzaI fila31
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover35 (s : Registros) (x y : Nat) :
    R 35 {s with r12:=x, r9:=y} 37 {s with r12:=0, r9:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila35; exact .id _
  | succ x ih =>
    avanzaP fila35 con x
    avanzaI fila36
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover55 (s : Registros) (x y : Nat) :
    R 55 {s with r8:=x, r15:=y} 57 {s with r8:=0, r15:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila55; exact .id _
  | succ x ih =>
    avanzaP fila55 con x
    avanzaI fila56
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover59 (s : Registros) (x y : Nat) :
    R 59 {s with r8:=x, r16:=y} 61 {s with r8:=0, r16:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila59; exact .id _
  | succ x ih =>
    avanzaP fila59 con x
    avanzaI fila60
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover64 (s : Registros) (x y : Nat) :
    R 64 {s with r8:=x, r17:=y} 66 {s with r8:=0, r17:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila64; exact .id _
  | succ x ih =>
    avanzaP fila64 con x
    avanzaI fila65
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover70 (s : Registros) (x y : Nat) :
    R 70 {s with r14:=x, r25:=y} 72 {s with r14:=0, r25:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila70; exact .id _
  | succ x ih =>
    avanzaP fila70 con x
    avanzaI fila71
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover73 (s : Registros) (x y : Nat) :
    R 73 {s with r15:=x, r26:=y} 75 {s with r15:=0, r26:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila73; exact .id _
  | succ x ih =>
    avanzaP fila73 con x
    avanzaI fila74
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover76 (s : Registros) (x y : Nat) :
    R 76 {s with r16:=x, r27:=y} 78 {s with r16:=0, r27:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila76; exact .id _
  | succ x ih =>
    avanzaP fila76 con x
    avanzaI fila77
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover79 (s : Registros) (x y : Nat) :
    R 79 {s with r17:=x, r28:=y} 81 {s with r17:=0, r28:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila79; exact .id _
  | succ x ih =>
    avanzaP fila79 con x
    avanzaI fila80
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover110 (s : Registros) (x y : Nat) :
    R 110 {s with r28:=x, r11:=y} 112 {s with r28:=0, r11:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila110; exact .id _
  | succ x ih =>
    avanzaP fila110 con x
    avanzaI fila111
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover113 (s : Registros) (x y : Nat) :
    R 113 {s with r27:=x, r11:=y} 115 {s with r27:=0, r11:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila113; exact .id _
  | succ x ih =>
    avanzaP fila113 con x
    avanzaI fila114
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover141 (s : Registros) (x y : Nat) :
    R 141 {s with r12:=x, r8:=y} 143 {s with r12:=0, r8:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila141; exact .id _
  | succ x ih =>
    avanzaP fila141 con x
    avanzaI fila142
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem mover146 (s : Registros) (x y : Nat) :
    R 146 {s with r12:=x, r9:=y} 148 {s with r12:=0, r9:=y+x} := by
  induction x generalizing y with
  | zero => avanzaZ fila146; exact .id _
  | succ x ih =>
    avanzaP fila146 con x
    avanzaI fila147
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1)

theorem copia27 (s : Registros) (x y t : Nat) :
    R 27 {s with r10:=x, r6:=y, r12:=t} 32
      {s with r10:=t+x, r6:=y+x, r12:=0} := by
  induction x generalizing y t with
  | zero =>
    avanzaZ fila27
    simpa using mover30 {s with r6:=y} t 0
  | succ x ih =>
    avanzaP fila27 con x
    avanzaI fila28
    avanzaI fila29
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1) (t+1)

theorem copia32 (s : Registros) (x y t : Nat) :
    R 32 {s with r9:=x, r13:=y, r12:=t} 37
      {s with r9:=t+x, r13:=y+x, r12:=0} := by
  induction x generalizing y t with
  | zero =>
    avanzaZ fila32
    simpa using mover35 {s with r13:=y} t 0
  | succ x ih =>
    avanzaP fila32 con x
    avanzaI fila33
    avanzaI fila34
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1) (t+1)

theorem copia138 (s : Registros) (x y t : Nat) :
    R 138 {s with r8:=x, r33:=y, r12:=t} 143
      {s with r8:=t+x, r33:=y+x, r12:=0} := by
  induction x generalizing y t with
  | zero =>
    avanzaZ fila138
    simpa using mover141 {s with r33:=y} t 0
  | succ x ih =>
    avanzaP fila138 con x
    avanzaI fila139
    avanzaI fila140
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1) (t+1)

theorem copia143 (s : Registros) (x y t : Nat) :
    R 143 {s with r9:=x, r34:=y, r12:=t} 148
      {s with r9:=t+x, r34:=y+x, r12:=0} := by
  induction x generalizing y t with
  | zero =>
    avanzaZ fila143
    simpa using mover146 {s with r34:=y} t 0
  | succ x ih =>
    avanzaP fila143 con x
    avanzaI fila144
    avanzaI fila145
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (y+1) (t+1)

end H12.Maquina
