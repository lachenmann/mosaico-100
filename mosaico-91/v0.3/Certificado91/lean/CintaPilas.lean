import CintaRutinas
/- Pilas de símbolos de cinta, con el extremo más cercano en primer lugar.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Cinta
open FJ10.Univ Cmd
set_option maxHeartbeats 1800000
abbrev Pila := List Bool
def numero : Pila → Nat
  | [] => 0
  | i::l => 2*numero l+i.toNat

theorem extrae_numero (l : Pila) : numero l = 2*numero l.tail+(l.headD false).toNat := by
  cases l <;> rfl

def mete (r : Nat) (b : Bool) (k : Cmd) :=
  pasa r 4 true (pasa 4 r false (if b then mas r k else k))

def quita (r : Nat) (k : Bool → Cmd) :=
  mitad r 4 (pasa 4 r false (k false)) (pasa 4 r false (k true))

variable {L : Tabla} {r : Nat} {B : Nat → Nat → Banco} {k : Cmd} {i : Bool}

theorem cabe_mete (h : Cabe L (mete r i k)) : Cabe L k := by
  have v := (cabe_pasa.mp (cabe_pasa.mp h).2.2.2).2.2.2
  cases i
  · exact v
  · exact (cabe_mas.mp v).2

theorem cabe_quita {c : Bool → Cmd} (h : Cabe L (quita r c)) (j : Bool) : Cabe L (c j) := by
  obtain ⟨_,_,_,z,u⟩ := cabe_mitad.mp h
  cases j
  · exact (cabe_pasa.mp z).2.2.2
  · exact (cabe_pasa.mp u).2.2.2

variable (ent : Nat → Cmd)
theorem apilar (h : Par r 4 B) (hc : Cabe L (mete r i k)) (x : Nat) :
    Via L ent (mete r i k) (B x 0) k (B (2*x+i.toNat) 0) := by
  have a := bucle ent h (d:=true) (k:=pasa 4 r false (if i then mas r k else k)) hc x 0
  have b := bucle ent h.inv (cabe_pasa.mp hc).2.2.2 (2*x) 0
  simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at a b
  have c := a.trans b
  cases i
  · exact c
  · have fin := (cabe_pasa.mp (cabe_pasa.mp hc).2.2.2).2.2.2
    exact c.trans (masUno ent h (cabe_mas.mp fin).1 (2*x) 0)

theorem desapilar (h : Par r 4 B) {c : Bool → Cmd} (hc : Cabe L (quita r c)) (l : Pila) :
    Via L ent (quita r c) (B (numero l) 0) (c (l.headD false)) (B (numero l.tail) 0) := by
  rw [extrae_numero l]
  generalize l.headD false = i
  generalize numero l.tail = x
  have a := parte ent h (z:=pasa 4 r false (c false)) (u:=pasa 4 r false (c true)) hc x 0 i
  obtain ⟨_,_,_,z,u⟩ := cabe_mitad.mp hc
  simp only [Nat.zero_add] at a
  cases i
  · have b := bucle ent h.inv z x 0
    simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at b
    exact a.trans b
  · have b := bucle ent h.inv u x 0
    simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at b
    exact a.trans b

def banco (l r a t : Nat) : Banco := fun i =>
  if i=1 then l else if i=2 then r else if i=3 then a else if i=4 then t else 0

theorem izq (r a : Nat) : Par 1 4 (fun l t => banco l r a t) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩ <;>
    intro x y z <;> funext i <;> simp [banco,cambia] <;> grind
theorem der (l a : Nat) : Par 2 4 (fun r t => banco l r a t) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩ <;>
    intro x y z <;> funext i <;> simp [banco,cambia] <;> grind
theorem acum (l r : Nat) : Par 3 4 (fun a t => banco l r a t) := by
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩ <;>
    intro x y z <;> funext i <;> simp [banco,cambia] <;> grind

theorem borra (h : Par r 4 B) (hc : Cabe L (vaciar r k)) (a : Nat) :
    Via L ent (vaciar r k) (B a 0) k (B 0 0) := by
  have h0 := hc.inicio
  induction a with
  | zero =>
    exact .cons (Paso.cero (r:=r) (p:=pos L (vaciar r k)) (lee ent h0) (h.leeR 0 0)) (.nil ..)
  | succ a ih =>
    have hs := Paso.dec (r:=r) (z:=pos L k) (p:=pos L (vaciar r k))
      (f:=B (a+1) 0) (lee ent h0) (by rw [h.leeR]; omega)
    rw [h.leeR, h.ponR, Nat.add_sub_cancel] at hs
    exact .cons hs ih
end FJ10.Cinta
