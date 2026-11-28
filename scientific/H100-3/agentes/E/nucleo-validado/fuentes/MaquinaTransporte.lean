import MaquinaMovimientos

namespace H12.Maquina
open H100.Interprete H11.Fuente

def carga (e : Nat) := (List.range e.log2).reverse.map e.testBit

def cintaCon : List Bool → Nat → Nat
  | [], a => a
  | x::xs, a => 2*cintaCon xs a+x.toNat

def cinta (xs : List Bool) := cintaCon xs 1

theorem cintaPos (xs : List Bool) : 0 < cinta xs := by
  induction xs with
  | nil => decide
  | cons b xs ih => change 0 < 2*cinta xs+b.toNat; omega

theorem cargaPaso (e : Nat) (he : 2 ≤ e) :
    carga e = carga (e/2) ++ [e.testBit 0] := by
  unfold carga
  rw [Nat.log2_def e, ite_eq_left he, List.range_succ_eq_map]
  simp [List.map_reverse,List.map_map,Function.comp_def,Nat.testBit_succ]

theorem cintaAppend (xs ys : List Bool) (a : Nat) :
    cintaCon (xs++ys) a = cintaCon xs (cintaCon ys a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cintaCon,ih]

private theorem mitad (s : Registros) (x a d : Nat) :
    R 1 {s with r0:=x, r3:=a, r4:=d} 7
        {s with r0:=a+x/2, r3:=0, r4:=d+x%2} := by
  induction x using Nat.strongRecOn generalizing a with
  | ind x ih =>
    match x with
    | 0 =>
      avanzaZ fila1
      simpa using mover5 {s with r4:=d} a 0
    | 1 =>
      avanzaP fila1 con 0
      avanzaZ fila2
      avanzaI fila4
      simpa using mover5 {s with r4:=d+1} a 0
    | x+2 =>
      avanzaP fila1 con x+1
      avanzaP fila2 con x
      avanzaI fila3
      have h := ih x (by omega) (a+1)
      have add : a+1+x/2 = a+(x/2+1) := by omega
      have bit : x%2 = (x+2)%2 := by omega
      simpa only [add,bit] using h

private theorem doble (s : Registros) (r d : Nat) :
    R 9 {s with r2:=r, r5:=d} 14 {s with r2:=d+2*r, r5:=0} := by
  induction r generalizing d with
  | zero => avanzaZ fila9; simpa using mover12 s d 0
  | succ r ih =>
    avanzaP fila9 con r
    avanzaI fila10
    avanzaI fila11
    have z : d+1+1+2*r=d+2*(r+1) := by omega
    simpa only [z] using ih (d+1+1)

/-- Desde la cabecera del bucle se invierte exactamente la carga pública, incluido el centinela. -/
theorem invertir (s : Registros) (e a : Nat) (he : 0<e) :
    R 1 {s with r0:=e, r2:=a, r3:=0, r4:=0, r5:=0} 17
      {s with r0:=0, r2:=cintaCon (carga e) a, r3:=0, r4:=0, r5:=0} := by
  induction e using Nat.strongRecOn generalizing a with
  | ind e ih =>
    apply (mitad {s with r2:=a,r5:=0} e 0 0).trans
    by_cases un : e=1
    · subst e
      avanzaZ fila7
      avanzaP fila16 con 0
      avanzaZ fila16
      exact .id _
    · have ge : 2 ≤ e := by omega
      obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (show e/2 ≠ 0 by omega)
      simp only [Nat.zero_add,hq]
      avanzaP fila7 con q
      avanzaI fila8
      apply (doble {s with r0:=q+1,r3:=0,r4:=e%2} a 0).trans
      have recu (a' : Nat) := ih (e/2) (by omega) a' (by omega)
      rw [cargaPaso e ge,cintaAppend]
      by_cases bit : e%2=0
      · rw [Nat.mod_two_eq_zero_iff_testBit_zero.mp bit]
        simp only [bit]
        avanzaZ fila14
        simpa [cintaCon,hq] using recu (2*a)
      · have bit1 : e%2=1 := by omega
        rw [Nat.mod_two_eq_one_iff_testBit_zero.mp bit1]
        simp only [bit1]
        avanzaP fila14 con 0
        avanzaI fila15
        simpa [cintaCon,hq] using recu (2*a+1)

theorem entradaCampo (e p : Nat) (he : 0<e) :
    R 0 (inicial e p) 122 {r1:=p,r6:=cinta (carga e),r7:=1} := by
  avanzaI fila0
  apply (invertir {r1:=p} e 1 he).trans
  apply (mover17 {r1:=p} (cinta (carga e)) 0).trans
  avanzaI fila19
  exact .id _

private theorem bancoCampo (s : Registros) (t a d f : Nat) :
    campoB (banco s) t a d f = banco {s with r6:=t,r3:=a,r4:=d,r8:=f} := by
  funext i
  separaRegistro i

private theorem campoBien (xs : List Bool) (n : Nat) (resto : List Bool)
    (h : campo xs=some (n,resto)) : cinta xs = bloque n (cinta resto) := by
  induction xs generalizing n resto with
  | nil => simp [campo] at h
  | cons b xs ih =>
    cases b with
    | false => simp [campo] at h; obtain ⟨rfl,rfl⟩ := h; rfl
    | true =>
      cases h' : campo xs with
      | none => simp [campo,h'] at h
      | some y =>
        obtain ⟨v,t⟩ := y
        simp [campo,h'] at h
        obtain ⟨rfl,rfl⟩ := h
        change 2*cinta xs+1 = 2*bloque v (cinta t)+1
        rw [ih v t h']

private theorem campoMal (xs : List Bool) (h : campo xs=none) :
    cinta xs=truncado xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b with
    | false => simp [campo] at h
    | true =>
      cases h' : campo xs with
      | some v => simp [campo,h'] at h
      | none => change 2*cinta xs+1=2*truncado xs.length+1; rw [ih h']

theorem campoValido (s : Registros) (xs : List Bool) (f n : Nat) (tail : List Bool)
    (h : campo xs=some (n,tail)) :
    R 122 {s with r6:=cinta xs,r3:=0,r4:=0,r8:=f} 132
      {s with r6:=cinta tail,r3:=0,r4:=0,r8:=f+n} := by
  rw [campoBien xs n tail h]
  simpa only [bancoCampo] using leeCampoLiteral (banco s) n (cinta tail) f (cintaPos _)

theorem campoInvalido (s : Registros) (xs : List Bool) (f : Nat) (h : campo xs=none) :
    R 122 {s with r6:=cinta xs,r3:=0,r4:=0,r8:=f} 212
      {s with r6:=0,r3:=0,r4:=1,r8:=f+xs.length} := by
  rw [campoMal xs h]
  simpa only [bancoCampo] using rechazaCampoTruncado (banco s) xs.length f

end H12.Maquina
