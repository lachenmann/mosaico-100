import UnivTraza
/- Compilación de bloques finitos a contadores de una unidad.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Cinta
open FJ10.Univ

inductive Cmd where
 | ir (q : Nat)
 | mas (r : Nat) (k : Cmd)
 | menos (r : Nat) (z p : Cmd)
 | sacar (r : Nat) (k : Cmd)
 | vaciar (r : Nat) (k : Cmd)
 | pasa (r t : Nat) (doble : Bool) (k : Cmd)
 | mitad (r t : Nat) (z u : Cmd)
 deriving DecidableEq

open Cmd
abbrev Tabla := List Cmd
def pos (L : Tabla) (c : Cmd) : Nat :=
  if c ∈ L then L.idxOf c else 0

def pasoDos (r t : Nat) (d : Bool) (k : Cmd) : Cmd :=
  let v := pasa r t d k
  mas t (if d then mas t v else v)

def impar (r t : Nat) (z u : Cmd) : Cmd :=
  menos r u (mas t (mitad r t z u))

/-- El primer elemento de cada bloque se compila en una sola instrucción.
    Las etiquetas auxiliares sólo realizan tareas internas. -/
def instr (L : Tabla) (ent : Nat → Cmd) (c : Cmd) : Orden :=
  match c with
  | ir q => .dec 0 (pos L (ent q)) (pos L (ent q))
  | mas r k => .inc r (pos L k)
  | menos r z p => .dec r (pos L z) (pos L p)
  | sacar r k => .out r (pos L k)
  | vaciar r k => .dec r (pos L k) (pos L c)
  | pasa r t d k => .dec r (pos L k) (pos L (pasoDos r t d k))
  | mitad r t z u => .dec r (pos L z) (pos L (impar r t z u))

def prog (L : Tabla) (ent : Nat → Cmd) : Programa := L.map (instr L ent)

theorem indice {L : Tabla} (h : 0 < L.length) (c : Cmd) : pos L c < L.length := by
  unfold pos
  split
  · exact List.idxOf_lt_length_iff.mpr ‹_›
  · exact h

theorem valido (L : Tabla) (ent : Nat → Cmd) (h : 0 < L.length) :
    Admisible (prog L ent) := by
  constructor
  · simpa [prog] using h
  · intro i hi
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hi
    cases c <;> simp [prog, instr, Destinos, indice h]

theorem lee {L : Tabla} {c : Cmd} (ent : Nat → Cmd) (hc : c ∈ L) :
    (prog L ent)[pos L c]? = some (instr L ent c) := by
  have hj := List.idxOf_lt_length_iff.mpr hc
  simp only [prog, pos, ite_eq_left hc, List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem_idxOf hj, Option.map_some]

def bloque : Cmd → Tabla
  | .ir q => [ir q]
  | .mas r k => mas r k :: bloque k
  | .menos r z u => menos r z u :: (bloque z ++ bloque u)
  | .sacar r k => sacar r k :: bloque k
  | .vaciar r k => vaciar r k :: bloque k
  | .pasa r t d k =>
    pasa r t d k :: pasoDos r t d k :: mas t (pasa r t d k) :: bloque k
  | .mitad r t z u =>
    mitad r t z u :: impar r t z u :: mas t (mitad r t z u) :: (bloque z ++ bloque u)

def Cabe (L : Tabla) (c : Cmd) := ∀ i ∈ bloque c, i ∈ L

theorem Cabe.inicio {L : Tabla} {c : Cmd} (h : Cabe L c) : c ∈ L := by
  apply h
  cases c <;> simp [bloque]

@[simp] theorem cabe_pasa {L : Tabla} {r t : Nat} {d : Bool} {k : Cmd} :
    Cabe L (pasa r t d k) ↔ pasa r t d k ∈ L ∧ pasoDos r t d k ∈ L ∧
      mas t (pasa r t d k) ∈ L ∧ Cabe L k := by
  simp [Cabe,bloque]

@[simp] theorem cabe_mitad {L : Tabla} {r t : Nat} {z u : Cmd} :
    Cabe L (mitad r t z u) ↔ mitad r t z u ∈ L ∧ impar r t z u ∈ L ∧
      mas t (mitad r t z u) ∈ L ∧ Cabe L z ∧ Cabe L u := by
  simp [Cabe,bloque,or_imp,forall_and]

@[simp] theorem cabe_mas {L : Tabla} {r : Nat} {k : Cmd} :
    Cabe L (mas r k) ↔ mas r k ∈ L ∧ Cabe L k := by simp [Cabe,bloque]

@[simp] theorem cabe_sacar {L : Tabla} {r : Nat} {k : Cmd} :
    Cabe L (sacar r k) ↔ sacar r k ∈ L ∧ Cabe L k := by simp [Cabe,bloque]

@[simp] theorem cabe_vaciar {L : Tabla} {r : Nat} {k : Cmd} :
    Cabe L (vaciar r k) ↔ vaciar r k ∈ L ∧ Cabe L k := by simp [Cabe,bloque]

end FJ10.Cinta
