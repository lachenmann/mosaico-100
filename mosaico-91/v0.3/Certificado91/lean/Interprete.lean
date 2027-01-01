import Std

/- Semántica literal de la tabla ensamblada. El cotejo de 213 entradas con el
   ensamblador Python se realiza con experimentos/interprete_cotejo.py. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace H100.Interprete

inductive Instr where
  | inc (r j : Nat)
  | dec (r z s : Nat)
  | salta (j : Nat)
  | acepta
  | rechaza
  deriving DecidableEq, Repr

def programa (k : Nat) : Option Instr :=
  match k / 16 with
  | 0 => (#[
      .inc 2 1, -- 0
      .dec 0 5 2, -- 1
      .dec 0 4 3, -- 2
      .inc 3 1, -- 3
      .inc 4 5, -- 4
      .dec 3 7 6, -- 5
      .inc 0 5, -- 6
      .dec 0 16 8, -- 7
      .inc 0 9, -- 8
      .dec 2 12 10, -- 9
      .inc 5 11, -- 10
      .inc 5 9, -- 11
      .dec 5 14 13, -- 12
      .inc 2 12, -- 13
      .dec 4 1 15, -- 14
      .inc 2 1 -- 15
    ] : Array Instr)[k%16]?
   | 1 => (#[
      .dec 4 17 16, -- 16
      .dec 2 19 18, -- 17
      .inc 6 17, -- 18
      .inc 7 122, -- 19
      .dec 8 22 21, -- 20
      .inc 9 20, -- 21
      .dec 9 212 23, -- 22
      .inc 9 24, -- 23
      .dec 6 26 25, -- 24
      .inc 10 24, -- 25
      .inc 11 27, -- 26
      .dec 10 30 28, -- 27
      .inc 6 29, -- 28
      .inc 12 27, -- 29
      .dec 12 32 31, -- 30
      .inc 10 30 -- 31
    ] : Array Instr)[k%16]?
  | 2 => (#[
      .dec 9 35 33, -- 32
      .inc 13 34, -- 33
      .inc 12 32, -- 34
      .dec 12 37 36, -- 35
      .inc 9 35, -- 36
      .dec 13 82 38, -- 37
      .dec 14 39 38, -- 38
      .dec 15 40 39, -- 39
      .dec 16 41 40, -- 40
      .dec 17 42 41, -- 41
      .inc 18 122, -- 42
      .dec 8 66 44, -- 43
      .dec 8 47 45, -- 44
      .dec 8 48 46, -- 45
      .dec 8 51 212, -- 46
      .inc 14 54 -- 47
    ] : Array Instr)[k%16]?
  | 3 => (#[
      .inc 19 49, -- 48
      .inc 14 50, -- 49
      .inc 14 54, -- 50
      .inc 14 52, -- 51
      .inc 14 53, -- 52
      .inc 14 54, -- 53
      .inc 20 122, -- 54
      .dec 8 57 56, -- 55
      .inc 15 55, -- 56
      .inc 21 122, -- 57
      .inc 22 138, -- 58
      .dec 8 61 60, -- 59
      .inc 16 59, -- 60
      .dec 19 66 62, -- 61
      .inc 23 122, -- 62
      .inc 24 138 -- 63
    ] : Array Instr)[k%16]?
  | 4 => (#[
      .dec 8 66 65, -- 64
      .inc 17 64, -- 65
      .dec 11 37 67, -- 66
      .dec 11 69 68, -- 67
      .inc 11 37, -- 68
      .dec 25 70 69, -- 69
      .dec 14 72 71, -- 70
      .inc 25 70, -- 71
      .dec 26 73 72, -- 72
      .dec 15 75 74, -- 73
      .inc 26 73, -- 74
      .dec 27 76 75, -- 75
      .dec 16 78 77, -- 76
      .inc 27 76, -- 77
      .dec 28 79 78, -- 78
      .dec 17 81 80 -- 79
    ] : Array Instr)[k%16]?
  | 5 => (#[
      .inc 28 79, -- 80
      .salta 37, -- 81
      .dec 6 212 83, -- 82
      .dec 6 84 212, -- 83
      .dec 25 212 85, -- 84
      .dec 26 89 86, -- 85
      .inc 29 171, -- 86
      .inc 30 184, -- 87
      .salta 85, -- 88
      .inc 31 171, -- 89
      .dec 25 108 91, -- 90
      .dec 25 109 92, -- 91
      .dec 32 95 93, -- 92
      .inc 33 94, -- 93
      .inc 12 92, -- 94
      .dec 12 97 96 -- 95
    ] : Array Instr)[k%16]?
  | 6 => (#[
      .inc 32 95, -- 96
      .dec 1 100 98, -- 97
      .inc 34 99, -- 98
      .inc 12 97, -- 99
      .dec 12 102 101, -- 100
      .inc 1 100, -- 101
      .dec 33 104 103, -- 102
      .dec 34 105 102, -- 103
      .dec 34 211 105, -- 104
      .dec 33 106 105, -- 105
      .dec 34 107 106, -- 106
      .salta 113, -- 107
      .inc 32 113, -- 108
      .dec 32 113 110, -- 109
      .dec 28 112 111, -- 110
      .inc 11 110 -- 111
    ] : Array Instr)[k%16]?
  | 7 => (#[
      .salta 115, -- 112
      .dec 27 115 114, -- 113
      .inc 11 113, -- 114
      .inc 11 116, -- 115
      .inc 35 155, -- 116
      .dec 36 27 118, -- 117
      .inc 36 119, -- 118
      .inc 37 199, -- 119
      .inc 38 155, -- 120
      .salta 117, -- 121
      .dec 6 126 123, -- 122
      .dec 6 125 124, -- 123
      .inc 3 122, -- 124
      .inc 4 126, -- 125
      .dec 3 128 127, -- 126
      .inc 6 126 -- 127
    ] : Array Instr)[k%16]?
  | 8 => (#[
      .dec 6 212 129, -- 128
      .inc 6 130, -- 129
      .dec 4 132 131, -- 130
      .inc 8 122, -- 131
      .dec 7 133 20, -- 132
      .dec 18 134 43, -- 133
      .dec 20 135 55, -- 134
      .dec 21 136 58, -- 135
      .dec 23 137 63, -- 136
      .salta 212, -- 137
      .dec 8 141 139, -- 138
      .inc 33 140, -- 139
      .inc 12 138, -- 140
      .dec 12 143 142, -- 141
      .inc 8 141, -- 142
      .dec 9 146 144 -- 143
    ] : Array Instr)[k%16]?
  | 9 => (#[
      .inc 34 145, -- 144
      .inc 12 143, -- 145
      .dec 12 148 147, -- 146
      .inc 9 146, -- 147
      .dec 33 150 149, -- 148
      .dec 34 212 148, -- 149
      .dec 34 212 151, -- 150
      .dec 34 152 151, -- 151
      .dec 22 153 59, -- 152
      .dec 24 154 64, -- 153
      .salta 212, -- 154
      .dec 39 158 156, -- 155
      .inc 5 157, -- 156
      .inc 5 155, -- 157
      .dec 5 160 159, -- 158
      .inc 39 158 -- 159
    ] : Array Instr)[k%16]?
  | 10 => (#[
      .inc 39 161, -- 160
      .dec 32 168 162, -- 161
      .dec 39 165 163, -- 162
      .inc 5 164, -- 163
      .inc 5 162, -- 164
      .dec 5 167 166, -- 165
      .inc 39 165, -- 166
      .salta 161, -- 167
      .dec 35 169 117, -- 168
      .dec 38 170 121, -- 169
      .salta 212, -- 170
      .dec 39 181 172, -- 171
      .inc 39 173, -- 172
      .dec 39 177 174, -- 173
      .dec 39 176 175, -- 174
      .inc 3 173 -- 175
    ] : Array Instr)[k%16]?
  | 11 => (#[
      .inc 4 177, -- 176
      .dec 3 179 178, -- 177
      .inc 39 177, -- 178
      .dec 4 180 181, -- 179
      .inc 32 173, -- 180
      .dec 29 182 87, -- 181
      .dec 31 183 90, -- 182
      .salta 212, -- 183
      .dec 36 187 185, -- 184
      .inc 5 186, -- 185
      .inc 5 184, -- 186
      .dec 5 189 188, -- 187
      .inc 36 187, -- 188
      .inc 36 190, -- 189
      .dec 32 197 191, -- 190
      .dec 36 194 192 -- 191
    ] : Array Instr)[k%16]?
  | 12 => (#[
      .inc 5 193, -- 192
      .inc 5 191, -- 193
      .dec 5 196 195, -- 194
      .inc 36 194, -- 195
      .salta 190, -- 196
      .dec 30 198 88, -- 197
      .salta 212, -- 198
      .dec 36 209 200, -- 199
      .inc 36 201, -- 200
      .dec 36 205 202, -- 201
      .dec 36 204 203, -- 202
      .inc 3 201, -- 203
      .inc 4 205, -- 204
      .dec 3 207 206, -- 205
      .inc 36 205, -- 206
      .dec 4 208 209 -- 207
    ] : Array Instr)[k%16]?
  | 13 => (#[
      .inc 32 201, -- 208
      .dec 37 210 120, -- 209
      .salta 212, -- 210
      .acepta, -- 211
      .rechaza -- 212
    ] : Array Instr)[k%16]?
  | _ => none

private theorem fila122 : programa 122 = some (.dec 6 126 123) := rfl
private theorem fila123 : programa 123 = some (.dec 6 125 124) := rfl
private theorem fila124 : programa 124 = some (.inc 3 122) := rfl
private theorem fila125 : programa 125 = some (.inc 4 126) := rfl
private theorem fila126 : programa 126 = some (.dec 3 128 127) := rfl
private theorem fila127 : programa 127 = some (.inc 6 126) := rfl
private theorem fila128 : programa 128 = some (.dec 6 212 129) := rfl
private theorem fila129 : programa 129 = some (.inc 6 130) := rfl
private theorem fila130 : programa 130 = some (.dec 4 132 131) := rfl
private theorem fila131 : programa 131 = some (.inc 8 122) := rfl

abbrev Banco := Nat → Nat

structure Estado where
  pc : Nat
  reg : Banco

def pon (r : Banco) (i n : Nat) : Banco := fun j => if j = i then n else r j

inductive Paso : Estado → Estado → Prop where
  | inc {k r i j} (h : programa k = some (.inc i j)) :
    Paso ⟨k,r⟩ ⟨j,pon r i (r i + 1)⟩
  | cero {k r i z s} (h : programa k = some (.dec i z s)) (hz : r i = 0) :
    Paso ⟨k,r⟩ ⟨z,r⟩
  | pos {k r i z s v} (h : programa k = some (.dec i z s)) (hv : r i = v + 1) :
    Paso ⟨k,r⟩ ⟨s,pon r i v⟩
  | salta {k r j} (h : programa k = some (.salta j)) : Paso ⟨k,r⟩ ⟨j,r⟩

inductive Llega : Estado → Estado → Prop where
  | id (s) : Llega s s
  | mas {a b c} : Paso a b → Llega b c → Llega a c

theorem Llega.trans {a b c} (h : Llega a b) (h' : Llega b c) : Llega a c := by
  induction h with
  | id => exact h'
  | mas p _ ih => exact .mas p (ih h')

theorem Paso.llega {s t} (h : Paso s t) : Llega s t := .mas h (.id _)

-- Banco de la rutina de campo. Todos los demás registros pertenecen al llamante.
def campoB (b : Banco) (t a d f : Nat) : Banco := fun i =>
  if i = 6 then t else if i = 3 then a else if i = 4 then d else if i = 8 then f else b i

private theorem leeT (b : Banco) (t a d f : Nat) : campoB b t a d f 6 = t := rfl
private theorem leeA (b : Banco) (t a d f : Nat) : campoB b t a d f 3 = a := rfl
private theorem leeD (b : Banco) (t a d f : Nat) : campoB b t a d f 4 = d := rfl
private theorem leeF (b : Banco) (t a d f : Nat) : campoB b t a d f 8 = f := rfl

private theorem cambiaT (b : Banco) (t a d f v : Nat) :
    pon (campoB b t a d f) 6 v = campoB b v a d f := by
  funext i
  by_cases h : i = 6 <;> simp [pon,campoB,h]

private theorem cambiaA (b : Banco) (t a d f v : Nat) :
    pon (campoB b t a d f) 3 v = campoB b t v d f := by
  funext i
  by_cases h : i = 3 <;> simp_all [pon,campoB]

private theorem cambiaD (b : Banco) (t a d f v : Nat) :
    pon (campoB b t a d f) 4 v = campoB b t a v f := by
  funext i
  by_cases h : i = 4 <;> simp_all [pon,campoB]

private theorem cambiaF (b : Banco) (t a d f v : Nat) :
    pon (campoB b t a d f) 8 v = campoB b t a d v := by
  funext i
  by_cases h : i = 8 <;> simp_all [pon,campoB]

-- Los datos simbólicos quedan libres; por decide se resuelve el acceso a una fila fija.
private theorem transfiere (b : Banco) (t a d f : Nat) :
    Llega ⟨126,campoB b t a d f⟩ ⟨128,campoB b (t+a) 0 d f⟩ := by
  induction a generalizing t with
  | zero => exact (Paso.cero (k:=126) (z:=128) (i:=3) (s:=127) fila126 rfl).llega
  | succ a ih =>
    have p : Paso ⟨126,campoB b t (a+1) d f⟩ ⟨127,campoB b t a d f⟩ := by
      simpa only [cambiaA,leeA] using (Paso.pos (k:=126) (i:=3) (z:=128) (s:=127)
        (r:=campoB b t (a+1) d f) (v:=a) fila126 rfl)
    have q : Paso ⟨127,campoB b t a d f⟩ ⟨126,campoB b (t+1) a d f⟩ := by
      simpa only [cambiaT,leeT] using (Paso.inc (k:=127) (i:=6) (j:=126)
        (r:=campoB b t a d f) fila127)
    exact .mas p (.mas q (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (t+1)))

private theorem mitad (b : Banco) (t a d f : Nat) :
    Llega ⟨122,campoB b t a d f⟩ ⟨128,campoB b (a+t/2) 0 (d+t%2) f⟩ := by
  induction t using Nat.strongRecOn generalizing a with
  | ind t ih =>
   match t with
   | 0 =>
    exact .mas (Paso.cero (k:=122) (z:=126) (i:=6) (s:=123) fila122 rfl)
      (by simpa using transfiere b 0 a d f)
   | 1 =>
    have p : Paso ⟨122,campoB b 1 a d f⟩ ⟨123,campoB b 0 a d f⟩ := by
      simpa only [cambiaT,leeT] using (Paso.pos (k:=122) (i:=6) (z:=126) (s:=123)
        (r:=campoB b 1 a d f) (v:=0) fila122 rfl)
    have q : Paso ⟨125,campoB b 0 a d f⟩ ⟨126,campoB b 0 a (d+1) f⟩ := by
      simpa only [cambiaD,leeD] using (Paso.inc (k:=125) (i:=4) (j:=126)
        (r:=campoB b 0 a d f) fila125)
    exact .mas p (.mas (Paso.cero (k:=123) (z:=125) (i:=6) (s:=124) fila123 rfl) (.mas q
      (by simpa using transfiere b 0 a (d+1) f)))
   | t+2 =>
    have p : Paso ⟨122,campoB b (t+2) a d f⟩ ⟨123,campoB b (t+1) a d f⟩ := by
      simpa only [cambiaT,leeT] using (Paso.pos (k:=122) (i:=6) (z:=126) (s:=123)
        (r:=campoB b (t+2) a d f) (v:=t+1) fila122 rfl)
    have q : Paso ⟨123,campoB b (t+1) a d f⟩ ⟨124,campoB b t a d f⟩ := by
      simpa only [cambiaT,leeT] using (Paso.pos (k:=123) (i:=6) (z:=125) (s:=124)
        (r:=campoB b (t+1) a d f) (v:=t) fila123 rfl)
    have u : Paso ⟨124,campoB b t a d f⟩ ⟨122,campoB b t (a+1) d f⟩ := by
      simpa only [cambiaA,leeA] using (Paso.inc (k:=124) (i:=3) (j:=122)
        (r:=campoB b t a d f) fila124)
    have tail := ih t (by omega) (a+1)
    have eq1 : a + 1 + t/2 = a + (t+2)/2 := by omega
    have eq2 : t%2 = (t+2)%2 := by omega
    exact .mas p (.mas q (.mas u (by simpa only [eq1,← eq2] using tail)))



-- Después de quitar el bit, la prueba de la fila 128 preserva la cinta positiva.
private theorem restoPos (b : Banco) (q d f : Nat) :
    Llega ⟨128,campoB b (q+1) 0 d f⟩ ⟨130,campoB b (q+1) 0 d f⟩ := by
  have p : Paso ⟨128,campoB b (q+1) 0 d f⟩ ⟨129,campoB b q 0 d f⟩ := by
    simpa only [cambiaT] using (Paso.pos (k:=128) (i:=6) (z:=212) (s:=129)
      (r:=campoB b (q+1) 0 d f) (v:=q) fila128 rfl)
  have u : Paso ⟨129,campoB b q 0 d f⟩ ⟨130,campoB b (q+1) 0 d f⟩ := by
    simpa only [cambiaT,leeT] using (Paso.inc (k:=129) (i:=6) (j:=130)
      (r:=campoB b q 0 d f) fila129)
  exact .mas p u.llega

private theorem campoCero (b : Banco) (t f : Nat) (ht : 0 < t) :
    Llega ⟨122,campoB b (2*t) 0 0 f⟩ ⟨132,campoB b t 0 0 f⟩ := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have h := mitad b (2*(q+1)) 0 0 f
  have h' : Llega ⟨122,campoB b (2*(q+1)) 0 0 f⟩ ⟨128,campoB b (q+1) 0 0 f⟩ := by
    simpa using h
  exact (h'.trans (restoPos b q 0 f)).trans
    (Paso.cero (k:=130) (i:=4) (z:=132) (s:=131) fila130 rfl).llega

private theorem campoUno (b : Banco) (t f : Nat) (ht : 0 < t) :
    Llega ⟨122,campoB b (2*t+1) 0 0 f⟩ ⟨122,campoB b t 0 0 (f+1)⟩ := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have h := mitad b (2*(q+1)+1) 0 0 f
  have h' : Llega ⟨122,campoB b (2*(q+1)+1) 0 0 f⟩ ⟨128,campoB b (q+1) 0 1 f⟩ := by
    have e1 : (2*(q+1)+1)/2=q+1 := by omega
    have e2 : (2*(q+1)+1)%2=1 := by omega
    simpa only [e1,e2,Nat.zero_add] using h
  have p : Paso ⟨130,campoB b (q+1) 0 1 f⟩ ⟨131,campoB b (q+1) 0 0 f⟩ := by
    simpa only [cambiaD] using (Paso.pos (k:=130) (i:=4) (z:=132) (s:=131)
      (r:=campoB b (q+1) 0 1 f) (v:=0) fila130 rfl)
  have u : Paso ⟨131,campoB b (q+1) 0 0 f⟩ ⟨122,campoB b (q+1) 0 0 (f+1)⟩ := by
    simpa only [cambiaF,leeF] using (Paso.inc (k:=131) (i:=8) (j:=122)
      (r:=campoB b (q+1) 0 0 f) fila131)
  exact (h'.trans (restoPos b q 1 f)).trans (.mas p u.llega)

-- En la orientación del lector el primer bit es el de menor peso.
def bloque : Nat → Nat → Nat
  | 0, cola => 2*cola
  | n+1, cola => 2*bloque n cola + 1

theorem bloquePos (n cola : Nat) (h : 0 < cola) : 0 < bloque n cola := by
  cases n <;> simp [bloque] <;> omega

theorem leeCampoLiteral (b : Banco) (n cola f : Nat) (h : 0 < cola) :
    Llega ⟨122,campoB b (bloque n cola) 0 0 f⟩ ⟨132,campoB b cola 0 0 (f+n)⟩ := by
  induction n generalizing f with
  | zero => exact campoCero b cola f h
  | succ n ih =>
    exact (campoUno b (bloque n cola) f (bloquePos n cola h)).trans
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (f+1))

def truncado : Nat → Nat
  | 0 => 1
  | n+1 => 2*truncado n + 1

theorem rechazaCampoTruncado (b : Banco) (n f : Nat) :
    Llega ⟨122,campoB b (truncado n) 0 0 f⟩ ⟨212,campoB b 0 0 1 (f+n)⟩ := by
  induction n generalizing f with
  | zero =>
    have h := mitad b 1 0 0 f
    exact h.trans (Paso.cero (k:=128) (i:=6) (z:=212) (s:=129) fila128 rfl).llega
  | succ n ih =>
    have hn : 0 < truncado n := by cases n <;> simp [truncado]
    exact (campoUno b (truncado n) f hn).trans
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (f+1))

theorem posibilidadesCampo (t : Nat) (ht : 0 < t) :
    (∃ n cola, 0 < cola ∧ t = bloque n cola) ∨ (∃ n, t = truncado n) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h1 : t = 1
    · exact .inr ⟨0,h1⟩
    have hq : 0 < t/2 := by omega
    by_cases hpar : t % 2 = 0
    · exact .inl ⟨0, t/2, hq, by simp only [bloque]; omega⟩
    · have hbit : t = 2*(t/2)+1 := by omega
      cases ih (t/2) (by omega) hq with
      | inl he => obtain ⟨n,cola,hcola,hn⟩ := he; exact .inl ⟨n+1,cola,hcola,by
                      simpa only [bloque,← hn] using hbit⟩
      | inr he => obtain ⟨n,hn⟩ := he; exact .inr ⟨n+1,by
                      simpa only [truncado,← hn] using hbit⟩

theorem pasoDeterminista {x y z : Estado} (h : Paso x y) (h' : Paso x z) :
    y = z := by
  cases h <;> cases h' <;> simp_all

theorem aceptaTerminal (b : Banco) (s : Estado) : ¬ Paso ⟨211,b⟩ s := by
  have h : programa 211 = some .acepta := rfl
  intro hp
  cases hp <;> simp_all

theorem rechazaTerminal (b : Banco) (s : Estado) : ¬ Paso ⟨212,b⟩ s := by
  have h : programa 212 = some .rechaza := rfl
  intro hp
  cases hp <;> simp_all

#print axioms posibilidadesCampo
#print axioms pasoDeterminista
#print axioms leeCampoLiteral
#print axioms rechazaCampoTruncado

end H100.Interprete
