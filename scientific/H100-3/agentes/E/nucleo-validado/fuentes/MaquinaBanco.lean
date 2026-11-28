import Interprete
import Fuente

set_option maxRecDepth 8192
namespace H12.Maquina
open H100.Interprete

/-- Instantánea de los cuarenta registros del programa. Los índices mayores tienen valor cero. -/
structure Registros where
  r0 : Nat := 0
  r1 : Nat := 0
  r2 : Nat := 0
  r3 : Nat := 0
  r4 : Nat := 0
  r5 : Nat := 0
  r6 : Nat := 0
  r7 : Nat := 0
  r8 : Nat := 0
  r9 : Nat := 0
  r10 : Nat := 0
  r11 : Nat := 0
  r12 : Nat := 0
  r13 : Nat := 0
  r14 : Nat := 0
  r15 : Nat := 0
  r16 : Nat := 0
  r17 : Nat := 0
  r18 : Nat := 0
  r19 : Nat := 0
  r20 : Nat := 0
  r21 : Nat := 0
  r22 : Nat := 0
  r23 : Nat := 0
  r24 : Nat := 0
  r25 : Nat := 0
  r26 : Nat := 0
  r27 : Nat := 0
  r28 : Nat := 0
  r29 : Nat := 0
  r30 : Nat := 0
  r31 : Nat := 0
  r32 : Nat := 0
  r33 : Nat := 0
  r34 : Nat := 0
  r35 : Nat := 0
  r36 : Nat := 0
  r37 : Nat := 0
  r38 : Nat := 0
  r39 : Nat := 0

def banco (s : Registros) : Banco
  | 0 => s.r0
  | 1 => s.r1
  | 2 => s.r2
  | 3 => s.r3
  | 4 => s.r4
  | 5 => s.r5
  | 6 => s.r6
  | 7 => s.r7
  | 8 => s.r8
  | 9 => s.r9
  | 10 => s.r10
  | 11 => s.r11
  | 12 => s.r12
  | 13 => s.r13
  | 14 => s.r14
  | 15 => s.r15
  | 16 => s.r16
  | 17 => s.r17
  | 18 => s.r18
  | 19 => s.r19
  | 20 => s.r20
  | 21 => s.r21
  | 22 => s.r22
  | 23 => s.r23
  | 24 => s.r24
  | 25 => s.r25
  | 26 => s.r26
  | 27 => s.r27
  | 28 => s.r28
  | 29 => s.r29
  | 30 => s.r30
  | 31 => s.r31
  | 32 => s.r32
  | 33 => s.r33
  | 34 => s.r34
  | 35 => s.r35
  | 36 => s.r36
  | 37 => s.r37
  | 38 => s.r38
  | 39 => s.r39
  | _ => 0

macro "separaRegistro " x:term : tactic => `(tactic|
  match $x:term with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | 10 => rfl
  | 11 => rfl
  | 12 => rfl
  | 13 => rfl
  | 14 => rfl
  | 15 => rfl
  | 16 => rfl
  | 17 => rfl
  | 18 => rfl
  | 19 => rfl
  | 20 => rfl
  | 21 => rfl
  | 22 => rfl
  | 23 => rfl
  | 24 => rfl
  | 25 => rfl
  | 26 => rfl
  | 27 => rfl
  | 28 => rfl
  | 29 => rfl
  | 30 => rfl
  | 31 => rfl
  | 32 => rfl
  | 33 => rfl
  | 34 => rfl
  | 35 => rfl
  | 36 => rfl
  | 37 => rfl
  | 38 => rfl
  | 39 => rfl
  | _+40 => rfl)

@[simp] theorem lee0 (s : Registros) : banco s 0 = s.r0 := rfl
@[simp] theorem pon0 (s : Registros) (n : Nat) : pon (banco s) 0 n = banco {s with r0 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee1 (s : Registros) : banco s 1 = s.r1 := rfl
@[simp] theorem pon1 (s : Registros) (n : Nat) : pon (banco s) 1 n = banco {s with r1 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee2 (s : Registros) : banco s 2 = s.r2 := rfl
@[simp] theorem pon2 (s : Registros) (n : Nat) : pon (banco s) 2 n = banco {s with r2 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee3 (s : Registros) : banco s 3 = s.r3 := rfl
@[simp] theorem pon3 (s : Registros) (n : Nat) : pon (banco s) 3 n = banco {s with r3 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee4 (s : Registros) : banco s 4 = s.r4 := rfl
@[simp] theorem pon4 (s : Registros) (n : Nat) : pon (banco s) 4 n = banco {s with r4 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee5 (s : Registros) : banco s 5 = s.r5 := rfl
@[simp] theorem pon5 (s : Registros) (n : Nat) : pon (banco s) 5 n = banco {s with r5 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee6 (s : Registros) : banco s 6 = s.r6 := rfl
@[simp] theorem pon6 (s : Registros) (n : Nat) : pon (banco s) 6 n = banco {s with r6 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee7 (s : Registros) : banco s 7 = s.r7 := rfl
@[simp] theorem pon7 (s : Registros) (n : Nat) : pon (banco s) 7 n = banco {s with r7 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee8 (s : Registros) : banco s 8 = s.r8 := rfl
@[simp] theorem pon8 (s : Registros) (n : Nat) : pon (banco s) 8 n = banco {s with r8 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee9 (s : Registros) : banco s 9 = s.r9 := rfl
@[simp] theorem pon9 (s : Registros) (n : Nat) : pon (banco s) 9 n = banco {s with r9 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee10 (s : Registros) : banco s 10 = s.r10 := rfl
@[simp] theorem pon10 (s : Registros) (n : Nat) : pon (banco s) 10 n = banco {s with r10 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee11 (s : Registros) : banco s 11 = s.r11 := rfl
@[simp] theorem pon11 (s : Registros) (n : Nat) : pon (banco s) 11 n = banco {s with r11 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee12 (s : Registros) : banco s 12 = s.r12 := rfl
@[simp] theorem pon12 (s : Registros) (n : Nat) : pon (banco s) 12 n = banco {s with r12 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee13 (s : Registros) : banco s 13 = s.r13 := rfl
@[simp] theorem pon13 (s : Registros) (n : Nat) : pon (banco s) 13 n = banco {s with r13 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee14 (s : Registros) : banco s 14 = s.r14 := rfl
@[simp] theorem pon14 (s : Registros) (n : Nat) : pon (banco s) 14 n = banco {s with r14 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee15 (s : Registros) : banco s 15 = s.r15 := rfl
@[simp] theorem pon15 (s : Registros) (n : Nat) : pon (banco s) 15 n = banco {s with r15 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee16 (s : Registros) : banco s 16 = s.r16 := rfl
@[simp] theorem pon16 (s : Registros) (n : Nat) : pon (banco s) 16 n = banco {s with r16 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee17 (s : Registros) : banco s 17 = s.r17 := rfl
@[simp] theorem pon17 (s : Registros) (n : Nat) : pon (banco s) 17 n = banco {s with r17 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee18 (s : Registros) : banco s 18 = s.r18 := rfl
@[simp] theorem pon18 (s : Registros) (n : Nat) : pon (banco s) 18 n = banco {s with r18 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee19 (s : Registros) : banco s 19 = s.r19 := rfl
@[simp] theorem pon19 (s : Registros) (n : Nat) : pon (banco s) 19 n = banco {s with r19 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee20 (s : Registros) : banco s 20 = s.r20 := rfl
@[simp] theorem pon20 (s : Registros) (n : Nat) : pon (banco s) 20 n = banco {s with r20 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee21 (s : Registros) : banco s 21 = s.r21 := rfl
@[simp] theorem pon21 (s : Registros) (n : Nat) : pon (banco s) 21 n = banco {s with r21 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee22 (s : Registros) : banco s 22 = s.r22 := rfl
@[simp] theorem pon22 (s : Registros) (n : Nat) : pon (banco s) 22 n = banco {s with r22 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee23 (s : Registros) : banco s 23 = s.r23 := rfl
@[simp] theorem pon23 (s : Registros) (n : Nat) : pon (banco s) 23 n = banco {s with r23 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee24 (s : Registros) : banco s 24 = s.r24 := rfl
@[simp] theorem pon24 (s : Registros) (n : Nat) : pon (banco s) 24 n = banco {s with r24 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee25 (s : Registros) : banco s 25 = s.r25 := rfl
@[simp] theorem pon25 (s : Registros) (n : Nat) : pon (banco s) 25 n = banco {s with r25 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee26 (s : Registros) : banco s 26 = s.r26 := rfl
@[simp] theorem pon26 (s : Registros) (n : Nat) : pon (banco s) 26 n = banco {s with r26 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee27 (s : Registros) : banco s 27 = s.r27 := rfl
@[simp] theorem pon27 (s : Registros) (n : Nat) : pon (banco s) 27 n = banco {s with r27 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee28 (s : Registros) : banco s 28 = s.r28 := rfl
@[simp] theorem pon28 (s : Registros) (n : Nat) : pon (banco s) 28 n = banco {s with r28 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee29 (s : Registros) : banco s 29 = s.r29 := rfl
@[simp] theorem pon29 (s : Registros) (n : Nat) : pon (banco s) 29 n = banco {s with r29 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee30 (s : Registros) : banco s 30 = s.r30 := rfl
@[simp] theorem pon30 (s : Registros) (n : Nat) : pon (banco s) 30 n = banco {s with r30 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee31 (s : Registros) : banco s 31 = s.r31 := rfl
@[simp] theorem pon31 (s : Registros) (n : Nat) : pon (banco s) 31 n = banco {s with r31 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee32 (s : Registros) : banco s 32 = s.r32 := rfl
@[simp] theorem pon32 (s : Registros) (n : Nat) : pon (banco s) 32 n = banco {s with r32 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee33 (s : Registros) : banco s 33 = s.r33 := rfl
@[simp] theorem pon33 (s : Registros) (n : Nat) : pon (banco s) 33 n = banco {s with r33 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee34 (s : Registros) : banco s 34 = s.r34 := rfl
@[simp] theorem pon34 (s : Registros) (n : Nat) : pon (banco s) 34 n = banco {s with r34 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee35 (s : Registros) : banco s 35 = s.r35 := rfl
@[simp] theorem pon35 (s : Registros) (n : Nat) : pon (banco s) 35 n = banco {s with r35 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee36 (s : Registros) : banco s 36 = s.r36 := rfl
@[simp] theorem pon36 (s : Registros) (n : Nat) : pon (banco s) 36 n = banco {s with r36 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee37 (s : Registros) : banco s 37 = s.r37 := rfl
@[simp] theorem pon37 (s : Registros) (n : Nat) : pon (banco s) 37 n = banco {s with r37 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee38 (s : Registros) : banco s 38 = s.r38 := rfl
@[simp] theorem pon38 (s : Registros) (n : Nat) : pon (banco s) 38 n = banco {s with r38 := n} := by
  funext j
  separaRegistro j

@[simp] theorem lee39 (s : Registros) : banco s 39 = s.r39 := rfl
@[simp] theorem pon39 (s : Registros) (n : Nat) : pon (banco s) 39 n = banco {s with r39 := n} := by
  funext j
  separaRegistro j

theorem fila0 : programa 0 = some (.inc 2 1) := rfl
theorem fila1 : programa 1 = some (.dec 0 5 2) := rfl
theorem fila2 : programa 2 = some (.dec 0 4 3) := rfl
theorem fila3 : programa 3 = some (.inc 3 1) := rfl
theorem fila4 : programa 4 = some (.inc 4 5) := rfl
theorem fila5 : programa 5 = some (.dec 3 7 6) := rfl
theorem fila6 : programa 6 = some (.inc 0 5) := rfl
theorem fila7 : programa 7 = some (.dec 0 16 8) := rfl
theorem fila8 : programa 8 = some (.inc 0 9) := rfl
theorem fila9 : programa 9 = some (.dec 2 12 10) := rfl
theorem fila10 : programa 10 = some (.inc 5 11) := rfl
theorem fila11 : programa 11 = some (.inc 5 9) := rfl
theorem fila12 : programa 12 = some (.dec 5 14 13) := rfl
theorem fila13 : programa 13 = some (.inc 2 12) := rfl
theorem fila14 : programa 14 = some (.dec 4 1 15) := rfl
theorem fila15 : programa 15 = some (.inc 2 1) := rfl
theorem fila16 : programa 16 = some (.dec 4 17 16) := rfl
theorem fila17 : programa 17 = some (.dec 2 19 18) := rfl
theorem fila18 : programa 18 = some (.inc 6 17) := rfl
theorem fila19 : programa 19 = some (.inc 7 122) := rfl
theorem fila20 : programa 20 = some (.dec 8 22 21) := rfl
theorem fila21 : programa 21 = some (.inc 9 20) := rfl
theorem fila22 : programa 22 = some (.dec 9 212 23) := rfl
theorem fila23 : programa 23 = some (.inc 9 24) := rfl
theorem fila24 : programa 24 = some (.dec 6 26 25) := rfl
theorem fila25 : programa 25 = some (.inc 10 24) := rfl
theorem fila26 : programa 26 = some (.inc 11 27) := rfl
theorem fila27 : programa 27 = some (.dec 10 30 28) := rfl
theorem fila28 : programa 28 = some (.inc 6 29) := rfl
theorem fila29 : programa 29 = some (.inc 12 27) := rfl
theorem fila30 : programa 30 = some (.dec 12 32 31) := rfl
theorem fila31 : programa 31 = some (.inc 10 30) := rfl
theorem fila32 : programa 32 = some (.dec 9 35 33) := rfl
theorem fila33 : programa 33 = some (.inc 13 34) := rfl
theorem fila34 : programa 34 = some (.inc 12 32) := rfl
theorem fila35 : programa 35 = some (.dec 12 37 36) := rfl
theorem fila36 : programa 36 = some (.inc 9 35) := rfl
theorem fila37 : programa 37 = some (.dec 13 82 38) := rfl
theorem fila38 : programa 38 = some (.dec 14 39 38) := rfl
theorem fila39 : programa 39 = some (.dec 15 40 39) := rfl
theorem fila40 : programa 40 = some (.dec 16 41 40) := rfl
theorem fila41 : programa 41 = some (.dec 17 42 41) := rfl
theorem fila42 : programa 42 = some (.inc 18 122) := rfl
theorem fila43 : programa 43 = some (.dec 8 66 44) := rfl
theorem fila44 : programa 44 = some (.dec 8 47 45) := rfl
theorem fila45 : programa 45 = some (.dec 8 48 46) := rfl
theorem fila46 : programa 46 = some (.dec 8 51 212) := rfl
theorem fila47 : programa 47 = some (.inc 14 54) := rfl
theorem fila48 : programa 48 = some (.inc 19 49) := rfl
theorem fila49 : programa 49 = some (.inc 14 50) := rfl
theorem fila50 : programa 50 = some (.inc 14 54) := rfl
theorem fila51 : programa 51 = some (.inc 14 52) := rfl
theorem fila52 : programa 52 = some (.inc 14 53) := rfl
theorem fila53 : programa 53 = some (.inc 14 54) := rfl
theorem fila54 : programa 54 = some (.inc 20 122) := rfl
theorem fila55 : programa 55 = some (.dec 8 57 56) := rfl
theorem fila56 : programa 56 = some (.inc 15 55) := rfl
theorem fila57 : programa 57 = some (.inc 21 122) := rfl
theorem fila58 : programa 58 = some (.inc 22 138) := rfl
theorem fila59 : programa 59 = some (.dec 8 61 60) := rfl
theorem fila60 : programa 60 = some (.inc 16 59) := rfl
theorem fila61 : programa 61 = some (.dec 19 66 62) := rfl
theorem fila62 : programa 62 = some (.inc 23 122) := rfl
theorem fila63 : programa 63 = some (.inc 24 138) := rfl
theorem fila64 : programa 64 = some (.dec 8 66 65) := rfl
theorem fila65 : programa 65 = some (.inc 17 64) := rfl
theorem fila66 : programa 66 = some (.dec 11 37 67) := rfl
theorem fila67 : programa 67 = some (.dec 11 69 68) := rfl
theorem fila68 : programa 68 = some (.inc 11 37) := rfl
theorem fila69 : programa 69 = some (.dec 25 70 69) := rfl
theorem fila70 : programa 70 = some (.dec 14 72 71) := rfl
theorem fila71 : programa 71 = some (.inc 25 70) := rfl
theorem fila72 : programa 72 = some (.dec 26 73 72) := rfl
theorem fila73 : programa 73 = some (.dec 15 75 74) := rfl
theorem fila74 : programa 74 = some (.inc 26 73) := rfl
theorem fila75 : programa 75 = some (.dec 27 76 75) := rfl
theorem fila76 : programa 76 = some (.dec 16 78 77) := rfl
theorem fila77 : programa 77 = some (.inc 27 76) := rfl
theorem fila78 : programa 78 = some (.dec 28 79 78) := rfl
theorem fila79 : programa 79 = some (.dec 17 81 80) := rfl
theorem fila80 : programa 80 = some (.inc 28 79) := rfl
theorem fila81 : programa 81 = some (.salta 37) := rfl
theorem fila82 : programa 82 = some (.dec 6 212 83) := rfl
theorem fila83 : programa 83 = some (.dec 6 84 212) := rfl
theorem fila84 : programa 84 = some (.dec 25 212 85) := rfl
theorem fila85 : programa 85 = some (.dec 26 89 86) := rfl
theorem fila86 : programa 86 = some (.inc 29 171) := rfl
theorem fila87 : programa 87 = some (.inc 30 184) := rfl
theorem fila88 : programa 88 = some (.salta 85) := rfl
theorem fila89 : programa 89 = some (.inc 31 171) := rfl
theorem fila90 : programa 90 = some (.dec 25 108 91) := rfl
theorem fila91 : programa 91 = some (.dec 25 109 92) := rfl
theorem fila92 : programa 92 = some (.dec 32 95 93) := rfl
theorem fila93 : programa 93 = some (.inc 33 94) := rfl
theorem fila94 : programa 94 = some (.inc 12 92) := rfl
theorem fila95 : programa 95 = some (.dec 12 97 96) := rfl
theorem fila96 : programa 96 = some (.inc 32 95) := rfl
theorem fila97 : programa 97 = some (.dec 1 100 98) := rfl
theorem fila98 : programa 98 = some (.inc 34 99) := rfl
theorem fila99 : programa 99 = some (.inc 12 97) := rfl
theorem fila100 : programa 100 = some (.dec 12 102 101) := rfl
theorem fila101 : programa 101 = some (.inc 1 100) := rfl
theorem fila102 : programa 102 = some (.dec 33 104 103) := rfl
theorem fila103 : programa 103 = some (.dec 34 105 102) := rfl
theorem fila104 : programa 104 = some (.dec 34 211 105) := rfl
theorem fila105 : programa 105 = some (.dec 33 106 105) := rfl
theorem fila106 : programa 106 = some (.dec 34 107 106) := rfl
theorem fila107 : programa 107 = some (.salta 113) := rfl
theorem fila108 : programa 108 = some (.inc 32 113) := rfl
theorem fila109 : programa 109 = some (.dec 32 113 110) := rfl
theorem fila110 : programa 110 = some (.dec 28 112 111) := rfl
theorem fila111 : programa 111 = some (.inc 11 110) := rfl
theorem fila112 : programa 112 = some (.salta 115) := rfl
theorem fila113 : programa 113 = some (.dec 27 115 114) := rfl
theorem fila114 : programa 114 = some (.inc 11 113) := rfl
theorem fila115 : programa 115 = some (.inc 11 116) := rfl
theorem fila116 : programa 116 = some (.inc 35 155) := rfl
theorem fila117 : programa 117 = some (.dec 36 27 118) := rfl
theorem fila118 : programa 118 = some (.inc 36 119) := rfl
theorem fila119 : programa 119 = some (.inc 37 199) := rfl
theorem fila120 : programa 120 = some (.inc 38 155) := rfl
theorem fila121 : programa 121 = some (.salta 117) := rfl
theorem fila122 : programa 122 = some (.dec 6 126 123) := rfl
theorem fila123 : programa 123 = some (.dec 6 125 124) := rfl
theorem fila124 : programa 124 = some (.inc 3 122) := rfl
theorem fila125 : programa 125 = some (.inc 4 126) := rfl
theorem fila126 : programa 126 = some (.dec 3 128 127) := rfl
theorem fila127 : programa 127 = some (.inc 6 126) := rfl
theorem fila128 : programa 128 = some (.dec 6 212 129) := rfl
theorem fila129 : programa 129 = some (.inc 6 130) := rfl
theorem fila130 : programa 130 = some (.dec 4 132 131) := rfl
theorem fila131 : programa 131 = some (.inc 8 122) := rfl
theorem fila132 : programa 132 = some (.dec 7 133 20) := rfl
theorem fila133 : programa 133 = some (.dec 18 134 43) := rfl
theorem fila134 : programa 134 = some (.dec 20 135 55) := rfl
theorem fila135 : programa 135 = some (.dec 21 136 58) := rfl
theorem fila136 : programa 136 = some (.dec 23 137 63) := rfl
theorem fila137 : programa 137 = some (.salta 212) := rfl
theorem fila138 : programa 138 = some (.dec 8 141 139) := rfl
theorem fila139 : programa 139 = some (.inc 33 140) := rfl
theorem fila140 : programa 140 = some (.inc 12 138) := rfl
theorem fila141 : programa 141 = some (.dec 12 143 142) := rfl
theorem fila142 : programa 142 = some (.inc 8 141) := rfl
theorem fila143 : programa 143 = some (.dec 9 146 144) := rfl
theorem fila144 : programa 144 = some (.inc 34 145) := rfl
theorem fila145 : programa 145 = some (.inc 12 143) := rfl
theorem fila146 : programa 146 = some (.dec 12 148 147) := rfl
theorem fila147 : programa 147 = some (.inc 9 146) := rfl
theorem fila148 : programa 148 = some (.dec 33 150 149) := rfl
theorem fila149 : programa 149 = some (.dec 34 212 148) := rfl
theorem fila150 : programa 150 = some (.dec 34 212 151) := rfl
theorem fila151 : programa 151 = some (.dec 34 152 151) := rfl
theorem fila152 : programa 152 = some (.dec 22 153 59) := rfl
theorem fila153 : programa 153 = some (.dec 24 154 64) := rfl
theorem fila154 : programa 154 = some (.salta 212) := rfl
theorem fila155 : programa 155 = some (.dec 39 158 156) := rfl
theorem fila156 : programa 156 = some (.inc 5 157) := rfl
theorem fila157 : programa 157 = some (.inc 5 155) := rfl
theorem fila158 : programa 158 = some (.dec 5 160 159) := rfl
theorem fila159 : programa 159 = some (.inc 39 158) := rfl
theorem fila160 : programa 160 = some (.inc 39 161) := rfl
theorem fila161 : programa 161 = some (.dec 32 168 162) := rfl
theorem fila162 : programa 162 = some (.dec 39 165 163) := rfl
theorem fila163 : programa 163 = some (.inc 5 164) := rfl
theorem fila164 : programa 164 = some (.inc 5 162) := rfl
theorem fila165 : programa 165 = some (.dec 5 167 166) := rfl
theorem fila166 : programa 166 = some (.inc 39 165) := rfl
theorem fila167 : programa 167 = some (.salta 161) := rfl
theorem fila168 : programa 168 = some (.dec 35 169 117) := rfl
theorem fila169 : programa 169 = some (.dec 38 170 121) := rfl
theorem fila170 : programa 170 = some (.salta 212) := rfl
theorem fila171 : programa 171 = some (.dec 39 181 172) := rfl
theorem fila172 : programa 172 = some (.inc 39 173) := rfl
theorem fila173 : programa 173 = some (.dec 39 177 174) := rfl
theorem fila174 : programa 174 = some (.dec 39 176 175) := rfl
theorem fila175 : programa 175 = some (.inc 3 173) := rfl
theorem fila176 : programa 176 = some (.inc 4 177) := rfl
theorem fila177 : programa 177 = some (.dec 3 179 178) := rfl
theorem fila178 : programa 178 = some (.inc 39 177) := rfl
theorem fila179 : programa 179 = some (.dec 4 180 181) := rfl
theorem fila180 : programa 180 = some (.inc 32 173) := rfl
theorem fila181 : programa 181 = some (.dec 29 182 87) := rfl
theorem fila182 : programa 182 = some (.dec 31 183 90) := rfl
theorem fila183 : programa 183 = some (.salta 212) := rfl
theorem fila184 : programa 184 = some (.dec 36 187 185) := rfl
theorem fila185 : programa 185 = some (.inc 5 186) := rfl
theorem fila186 : programa 186 = some (.inc 5 184) := rfl
theorem fila187 : programa 187 = some (.dec 5 189 188) := rfl
theorem fila188 : programa 188 = some (.inc 36 187) := rfl
theorem fila189 : programa 189 = some (.inc 36 190) := rfl
theorem fila190 : programa 190 = some (.dec 32 197 191) := rfl
theorem fila191 : programa 191 = some (.dec 36 194 192) := rfl
theorem fila192 : programa 192 = some (.inc 5 193) := rfl
theorem fila193 : programa 193 = some (.inc 5 191) := rfl
theorem fila194 : programa 194 = some (.dec 5 196 195) := rfl
theorem fila195 : programa 195 = some (.inc 36 194) := rfl
theorem fila196 : programa 196 = some (.salta 190) := rfl
theorem fila197 : programa 197 = some (.dec 30 198 88) := rfl
theorem fila198 : programa 198 = some (.salta 212) := rfl
theorem fila199 : programa 199 = some (.dec 36 209 200) := rfl
theorem fila200 : programa 200 = some (.inc 36 201) := rfl
theorem fila201 : programa 201 = some (.dec 36 205 202) := rfl
theorem fila202 : programa 202 = some (.dec 36 204 203) := rfl
theorem fila203 : programa 203 = some (.inc 3 201) := rfl
theorem fila204 : programa 204 = some (.inc 4 205) := rfl
theorem fila205 : programa 205 = some (.dec 3 207 206) := rfl
theorem fila206 : programa 206 = some (.inc 36 205) := rfl
theorem fila207 : programa 207 = some (.dec 4 208 209) := rfl

theorem fila208 : programa 208 = some (.inc 32 201) := rfl
theorem fila209 : programa 209 = some (.dec 37 210 120) := rfl
theorem fila210 : programa 210 = some (.salta 212) := rfl
theorem fila211 : programa 211 = some .acepta := rfl
theorem fila212 : programa 212 = some .rechaza := rfl

/-- Ejecución finita literal con extremos descritos por sus 40 registros. -/
abbrev R (k : Nat) (s : Registros) (j : Nat) (t : Registros) := Llega ⟨k,banco s⟩ ⟨j,banco t⟩
macro "avanzaI " f:term : tactic => `(tactic|
  (refine Llega.mas (Paso.inc $f) ?_; simp))
macro "avanzaP " f:term " con " n:term : tactic => `(tactic|
  (refine Llega.mas (Paso.pos (v := $n) $f (by simp <;> omega)) ?_; simp))
macro "avanzaZ " f:term : tactic => `(tactic|
  refine Llega.mas (Paso.cero $f (by simp)) ?_)

def inicial (e p : Nat) : Registros := {r0 := e, r1 := p}

end H12.Maquina
