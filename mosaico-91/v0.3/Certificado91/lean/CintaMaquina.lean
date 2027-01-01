import CintaPilas
/- Transductor determinista de una cinta binaria bilateral.
   El blanco es false. En cada lado se omiten los blancos infinitos del final.
   La salida sólo acumula bits y emite palabras, sin intervenir en el control.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Cinta
open FJ10.Univ Cmd
set_option maxHeartbeats 2000000

inductive Movimiento | iz | de | quieto
inductive Evento | silencio | bit (i : Bool) | fin
structure Accion (n : Nat) where
  estado : Fin (n+1)
  escribe : Bool
  mueve : Movimiento
  salida : Evento

abbrev Maquina (n : Nat) := Fin (n+1) → Bool → Accion n

structure Cfg (n : Nat) where
  q : Fin (n+1)
  l : Pila
  r : Pila
  a : Nat

variable {n : Nat}

def nuevo (a : Nat) : Evento → Nat
 | .silencio => a
 | .bit i => 2*a+i.toNat
 | .fin => 0

def lista (a : Nat) : Evento → List Nat
 | .fin => if a=0 then [] else [a]
 | _ => []

def aplicar (d : Accion n) (l r : Pila) (a : Nat) : Cfg n :=
  match d.mueve with
  | .iz => ⟨d.estado, l.tail, l.headD false :: d.escribe :: r, nuevo a d.salida⟩
  | .de => ⟨d.estado, d.escribe :: l, r, nuevo a d.salida⟩
  | .quieto => ⟨d.estado, l, d.escribe :: r, nuevo a d.salida⟩

def paso (M : Maquina n) (s : Cfg n) :=
  aplicar (M s.q (s.r.headD false)) s.l s.r.tail s.a

def instante (M : Maquina n) : Nat → Cfg n
 | 0 => ⟨0, [], [], 0⟩
 | t+1 => paso M (instante M t)

def eventos (M : Maquina n) (s : Cfg n) := lista s.a (M s.q (s.r.headD false)).salida
def enumera (M : Maquina n) (p : Nat) := ∃ t, p ∈ eventos M (instante M t)

/-- Convención de enumerabilidad sobre los enteros estrictamente positivos. -/
def CE (W : Nat → Prop) :=
  ∃ n, ∃ M : Maquina n, ∀ p : Nat, 0 < p → (W p ↔ enumera M p)

def señal (k : Cmd) : Evento → Cmd
 | .silencio => k
 | .bit i => mete 3 i k
 | .fin => sacar 3 (vaciar 3 k)

def accion (d : Accion n) : Cmd :=
  let fin := señal (ir d.estado.val) d.salida
  match d.mueve with
  | .iz => mete 2 d.escribe (quita 1 fun b => mete 2 b fin)
  | .de => mete 1 d.escribe fin
  | .quieto => mete 2 d.escribe fin

def entrada (M : Maquina n) (q : Nat) :=
  if h : q < n+1 then quita 2 (fun b => accion (M ⟨q,h⟩ b)) else ir 0

def tabla (M : Maquina n) : Tabla :=
  ir 0 :: ((List.range (n+1)).flatMap (fun q => ir q :: bloque (entrada M q)))

def traduce (M : Maquina n) : Programa := prog (tabla M) (entrada M)
def regs (s : Cfg n) : Banco := banco (numero s.l) (numero s.r) s.a 0

theorem cubre (M : Maquina n) (q : Fin (n+1)) :
    ir q.val ∈ tabla M ∧ Cabe (tabla M) (entrada M q.val) := by
  have inc (i : Cmd) (hi : i ∈ ir q.val :: bloque (entrada M q.val)) : i ∈ tabla M :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨q.val,List.mem_range.mpr q.isLt,hi⟩)
  exact ⟨inc _ (by simp), fun i hi => inc _ (List.mem_cons_of_mem _ hi)⟩

theorem bien (M : Maquina n) : Admisible (traduce M) :=
  valido _ _ (by simp [tabla])

variable {L : Tabla} (ent : Nat → Cmd)

theorem emisor {k : Cmd} {ev : Evento} (h : Cabe L (señal k ev)) (l r a : Nat) :
    Via L ent (señal k ev) (banco l r a 0) k (banco l r (nuevo a ev) 0) (lista a ev) := by
  cases ev with
  | silencio => exact .nil .. 
  | bit i => exact apilar ent (acum l r) h a
  | fin =>
    obtain ⟨hx,hy⟩ := cabe_sacar.mp h
    have tail := borra ent (acum l r) hy a
    by_cases ha : a = 0
    · subst a
      exact .cons (Paso.mudo (r:=3) (j:=pos L (vaciar 3 k)) (lee ent hx) rfl) tail
    · have hs := Paso.out (r:=3) (j:=pos L (vaciar 3 k)) (f:=banco l r a 0)
        (lee ent hx) (show 0<a from Nat.pos_of_ne_zero ha)
      simp only [lista, ite_eq_right ha]
      exact .cons hs tail

theorem movimiento (d : Accion n) (h : Cabe L (accion d)) (l r : Pila) (a : Nat) :
    Via L ent (accion d) (banco (numero l) (numero r) a 0) (ir d.estado.val)
      (regs (aplicar d l r a)) (lista a d.salida) := by
  rcases d with ⟨q, b, m, ev⟩
  let k := señal (ir q.val) ev
  cases m with
  | de =>
    change Cabe L (mete 1 b k) at h
    exact (apilar ent (izq (numero r) a) h (numero l)).trans
      (emisor ent (cabe_mete h) (numero (b::l)) (numero r) a)
  | quieto =>
    change Cabe L (mete 2 b k) at h
    exact (apilar ent (der (numero l) a) h (numero r)).trans
      (emisor ent (cabe_mete h) (numero l) (numero (b::r)) a)
  | iz =>
    change Cabe L (mete 2 b (quita 1 fun i => mete 2 i k)) at h
    have h1 := cabe_mete h
    have h2 := cabe_quita h1 (l.headD false)
    have s := apilar ent (der (numero l) a) h (numero r)
    have t := desapilar ent (izq (numero (b::r)) a) h1 l
    have v := apilar ent (der (numero l.tail) a) h2 (numero (b::r))
    exact s.trans (t.trans (v.trans (emisor ent (cabe_mete h2)
      (numero l.tail) (numero (l.headD false::b::r)) a)))

end FJ10.Cinta
