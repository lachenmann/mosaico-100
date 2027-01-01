import Cotas26
namespace E26.Realiza
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section

open E26.Plan E23.Bordes
open E18.Cinta E21.Concreta E22.Armonia E22.Puerto E23.Escala
open H11.Fuente Etapa15

theorem cambio {x y z : Nat → Nat} {a n U E S t : Nat}
    {l : List (E17.Fichas.Pieza A Q)}
    (g : E25.Diseno.Tabla (Banco.mk a n l U E S t) 524286 x y z)
    (u e s r : Nat) :
    E25.Diseno.Tabla (Banco.mk a n l u e s r) 524286 x y z :=
  ⟨g.uno,g.dos,g.tres,g.cuatro,g.hor,g.ver⟩

def base : Pesos := ⟨23,524287,0,0,0,0,0⟩
def realiza : Pesos :=
  E25.Cajas.arma 22020097 (23*22544384) (X (banco base)) (Y (banco base)) (Z (banco base))

theorem logro :
    Rango realiza ∧ Centro (clave realiza) (O realiza) ∧ L realiza=2122317736 := by
  have hn : (banco base).n=524287 := rfl
  have hd : 8≤D (banco base) := by change 8≤2^(23:Nat);decide
  have hl : (banco base).L.length=277757 := E21.Conteo.cantidad
  obtain ⟨hx,hy,hz,hp⟩ := E26.Cotas.columnas hd hn hl
  have h := E26.Plan.tabla hn
  have ht : E25.Diseno.Tabla (banco realiza) 524286
      (X (banco base)) (Y (banco base)) (Z (banco base)) :=
    cambio h (banco realiza).U (banco realiza).E (banco realiza).S (banco realiza).theta
  exact E25.Integra.concreto (p:=realiza) (f:=22020097) (l:=22544384) rfl rfl rfl hx hy hz hp ht

theorem caracterizacion {i v : Nat} (hi : 0<i) (hv : 0<v) :
    Emite i v ↔ ∃ R W J G X Y, Prefijo (clave realiza) R W J G X Y (2*q i*(v*v)) :=
  E23.Puerto.equivalencia logro.1 logro.2.1 hi hv

#print axioms cambio
#print axioms logro
#print axioms caracterizacion
end
end E26.Realiza
