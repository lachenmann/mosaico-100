import CintaBloques
/- Rutinas con registro auxiliar. Cada número de repeticiones es finito.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Cinta
open FJ10.Univ Cmd
set_option maxHeartbeats 2000000
variable {L : Tabla} {r t : Nat} {k z u : Cmd} {B : Nat → Nat → Banco}

/-- Las dos coordenadas son independientes. El resto del banco queda fijo. -/
structure Par (r t : Nat) (B : Nat → Nat → Banco) : Prop where
  leeR : ∀ a b, B a b r = a
  leeT : ∀ a b, B a b t = b
  ponR : ∀ a b v, cambia (B a b) r v = B v b
  ponT : ∀ a b v, cambia (B a b) t v = B a v

theorem Par.inv (h : Par r t B) : Par t r (fun a b => B b a) :=
  ⟨fun a b => h.leeT b a, fun a b => h.leeR b a, fun a b => h.ponT b a, fun a b => h.ponR b a⟩

abbrev Via (L : Tabla) (ent : Nat → Cmd) (c : Cmd) (v : Banco) (d : Cmd)
    (w : Banco) (sal : List Nat := []) :=
  Ruta (prog L ent) (pos L c) v (pos L d) w sal

variable (ent : Nat → Cmd)

theorem masUno (h : Par r t B) (hc : mas r k ∈ L) (a b : Nat) :
    Via L ent (mas r k) (B a b) k (B (a+1) b) := by
  have hs := Paso.inc (r:=r) (j:=pos L k) (f:=B a b) (lee ent hc)
  rw [h.leeR, h.ponR] at hs
  exact .cons hs (.nil ..)

theorem bucle {d : Bool} (h : Par r t B) (hc : Cabe L (pasa r t d k)) (a b : Nat) :
    Via L ent (pasa r t d k) (B a b) k (B 0 (b + if d then 2*a else a)) := by
  obtain ⟨h0,h1,h2,_⟩ := cabe_pasa.mp hc
  induction a generalizing b with
  | zero =>
    simp only [Nat.mul_zero,ite_self,Nat.add_zero]
    exact .cons (Paso.cero (r:=r) (p:=pos L (pasoDos r t d k)) (lee ent h0) (h.leeR 0 b)) (.nil ..)
  | succ a ih =>
    have hs := Paso.dec (r:=r) (z:=pos L k) (p:=pos L (pasoDos r t d k))
      (f:=B (a+1) b) (lee ent h0) (by rw [h.leeR]; omega)
    rw [h.leeR, h.ponR, Nat.add_sub_cancel] at hs
    cases d
    · have s := masUno ent h.inv h2 b a
      have u := s.trans (ih (b+1))
      simp only [Bool.false_eq_true, ↓reduceIte] at u ⊢
      rw [show b+(a+1) = b+1+a by omega]
      exact .cons hs u
    · have s := masUno ent h.inv (k:=mas t (pasa r t true k)) h1 b a
      have u := s.trans ((masUno ent h.inv h2 (b+1) a).trans (ih (b+2)))
      simp only [↓reduceIte] at u ⊢
      rw [show b+2*(a+1)= b+2+2*a by omega]
      exact .cons hs u

theorem parte (h : Par r t B) (hc : Cabe L (mitad r t z u)) (a b : Nat) (i : Bool) :
    Via L ent (mitad r t z u) (B (2*a+i.toNat) b) (if i then u else z) (B 0 (b+a)) := by
  obtain ⟨h0,h1,h2,_⟩ := cabe_mitad.mp hc
  have dec1 (n : Nat) (hp : 0<n) (w : Nat) :
      Paso (prog L ent) (pos L (mitad r t z u)) (B n w)
        (pos L (impar r t z u)) (B (n-1) w) none := by
    have hh := Paso.dec (r:=r) (z:=pos L z) (p:=pos L (impar r t z u))
      (f:=B n w) (lee ent h0) (by rw [h.leeR]; exact hp)
    rw [h.leeR, h.ponR] at hh
    exact hh
  induction a generalizing b with
  | zero =>
    cases i
    · exact .cons (Paso.cero (r:=r) (p:=pos L (impar r t z u)) (lee ent h0) (h.leeR 0 b)) (.nil ..)
    · exact .cons (dec1 1 (by decide) b) (.cons (Paso.cero (r:=r)
        (p:=pos L (mas t (mitad r t z u))) (lee ent h1) (h.leeR 0 b)) (.nil ..))
  | succ a ih =>
    let n := 2*a+i.toNat
    have h2d := Paso.dec (r:=r) (z:=pos L u) (p:=pos L (mas t (mitad r t z u)))
      (f:=B (n+1) b) (lee ent h1) (by rw [h.leeR]; omega)
    rw [h.leeR,h.ponR,Nat.add_sub_cancel] at h2d
    rw [show 2*(a+1)+i.toNat=n+2 by dsimp [n]; omega, show b+(a+1)=b+1+a by omega]
    exact .cons (dec1 (n+2) (by omega) b) (.cons h2d ((masUno ent h.inv h2 b n).trans (ih (b+1))))

end FJ10.Cinta
