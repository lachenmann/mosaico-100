import Integra25
namespace E26.Plan
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section


structure Linea where
  b : Nat
  f : Nat → Nat

structure Trio where
  a : Linea
  b : Linea
  c : Linea

def nula : Linea := ⟨0,fun _ => 0⟩
def color (p : Banco A Q) (g : Nat → Nat) (b : Nat) : Linea :=
  ⟨b,equil 524286 (peso p g)⟩

def h (p : Banco A Q) (i : Nat) : Trio :=
  let e := tag (horizontal p) i ∘ (codigo p).e
  ⟨color p (tag (horizontal p) i ∘ (codigo p).o) 0, color p e (bajo p e), nula⟩

def v (p : Banco A Q) (i : Nat) : Trio :=
  let s := tag (vertical p) i ∘ (codigo p).s
  ⟨color p (tag (vertical p) i ∘ (codigo p).n) 0, nula, color p s (bajo p s)⟩

def fila (p : Banco A Q) (r : Nat) : Trio :=
  if r=1 then ⟨⟨4194307,fun _ => 1⟩,nula,nula⟩
  else if r=2 then ⟨⟨7,fun _ => 0⟩,nula,nula⟩
  else if r=3 then ⟨⟨0,equil 524286 (mal p)⟩,nula,nula⟩
  else if r=4 then ⟨⟨0,equil 524286 (unica p.L.length)⟩,nula,nula⟩
  else if r<24 then h p (r-5)
  else v p (r-24)

def leeLinea (g : Linea) (i : Nat) := if i=0 then g.b else 8*g.f (i-1)
def filaDe (j : Nat) := (j-1)/524288+1
def armaCol (p : Banco A Q) (t : Trio → Linea) (j : Nat) :=
  if 0<j ∧ j≤22020096 then leeLinea (t (fila p (filaDe j))) (centro (filaDe j)-j) else 0
def X (p : Banco A Q) := armaCol p Trio.a
def Y (p : Banco A Q) := armaCol p Trio.b
def Z (p : Banco A Q) := armaCol p Trio.c

theorem recupera {r i : Nat} (hr : 1≤r) (hs : r≤42) (hi : i≤524287)
    (t : Trio → Linea) : armaCol p t (centro r-i) = leeLinea (t (fila p r)) i := by
  have ho : 0<centro r-i ∧ centro r-i≤22020096 := by unfold centro; omega
  have hh : filaDe (centro r-i)=r := by unfold filaDe centro; omega
  rw [armaCol,ite_eq_left ho,hh,show centro r-(centro r-i)=i by unfold centro;omega]

theorem canal {r : Nat} (hr : 1≤r) (hs : r≤42) (t : Trio → Linea) :
    Fila (armaCol p t) 524287 (centro r) (t (fila p r)).b (t (fila p r)).f := by
  constructor
  · exact recupera hr hs (i:=0) (by decide) t
  · intro i hi
    rw [recupera hr hs (by omega),leeLinea,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem canales {r : Nat} (hr : 1≤r) (hs : r≤42) :
    Tres (X p) (Y p) (Z p) 524287 (centro r) (fila p r).a.b (fila p r).b.b (fila p r).c.b
      (fila p r).a.f (fila p r).b.f (fila p r).c.f :=
  ⟨canal hr hs _,canal hr hs _,canal hr hs _⟩

theorem tabla (hn : p.n=524287) : E25.Diseno.Tabla p 524286 (X p) (Y p) (Z p) := by
  constructor
  · rw [hn]; exact canales (r:=1) (by decide) (by decide)
  · rw [hn]; exact canales (r:=2) (by decide) (by decide)
  · rw [hn]; exact canales (r:=3) (by decide) (by decide)
  · rw [hn]; exact canales (r:=4) (by decide) (by decide)
  · intro i hi
    rw [hn]
    have e : fila p (5+i)=h p i := by
      unfold fila
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_left (by omega),show 5+i-5=i by omega]
    have g := canales (p:=p) (r:=5+i) (by omega) (by omega)
    rw [e] at g
    exact g
  · intro i hi
    rw [hn]
    have e : fila p (24+i)=v p i := by
      unfold fila
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),show 24+i-24=i by omega]
    have g := canales (p:=p) (r:=24+i) (by omega) (by omega)
    rw [e] at g
    exact g

#print axioms recupera
#print axioms canales
#print axioms tabla
end
end E26.Plan
