import Telescopio26
namespace E26.Tramos
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section

open E26.Telescopio
variable {a : Nat → Nat} {r : Nat}

structure Perfil (a : Nat → Nat) : Prop where
  borde : Borde a
  primero : ∀ r, 1≤r → r≤4 → r≠2 → ∀ j, 1≤j → j≤524287 → a (centro r-j)≤8
  segundo : ∀ j, 1≤j → j≤524287 → a (centro 2-j)=0
  centroA : ∀ r, 1≤r → r≤4 → r≠2 → a (centro r-524288)≤65537
  centroB : ∀ r, 5≤r → r≤42 → a (centro r-524288)≤12
  colores : ∀ r, 5≤r → r≤42 → ∀ j, 1≤j → j≤524287 →
    a (centro r-j) ≤ (if j≤277757 ∨ j=524287 then 16 else 0)

def inicial (i : Nat) := 8*i+(if i=524287 then 65537 else 0)

theorem primeras (h : Perfil a) (hr : 1≤r) (hs : r≤4) (ht : r≠2) :
    conv a (K radix 524287) (centro r-1) ≤ 4444236 := by
  have g : ∀ i, i≤524287 → inicial i ≤ inicial 524287 := by
    intro i hi
    unfold inicial
    rw [ite_eq_left rfl]
    split <;> omega
  have e := E26.Telescopio.cota a inicial (j:=centro r-1) g (by
    intro i hi hn _
    rw [Nat.sub_sub,show 1+i=i+1 by omega]
    unfold inicial
    rw [ite_eq_right (show i-1≠524287 by omega)]
    by_cases hx : i=524287
    · rw [ite_eq_left hx,hx]
      rw [show 524287+1=524288 by decide]
      have hh := h.centroA r hr hs ht
      omega
    · rw [ite_eq_right hx]
      have hh := h.primero r hr hs ht (i+1) (by omega) (by omega)
      omega)
  have : inicial 524287=4259833 := by decide
  have := h.primero r hr hs ht 1 (by decide) (by decide)
  omega

def especial (i : Nat) := if i=524287 then 4194307 else 0

theorem segunda (h : Perfil a) :
    conv a (K radix 524287) (centro 2-1) ≤ 4444236 := by
  have g : ∀ i, i≤524287 → especial i ≤ especial 524287 := by
    intro i hi
    unfold especial
    rw [ite_eq_left rfl]
    split <;> omega
  have e := E26.Telescopio.cota a especial (j:=centro 2-1) g (by
    intro i hi hn _
    rw [Nat.sub_sub,show 1+i=i+1 by omega]
    unfold especial
    rw [ite_eq_right (show i-1≠524287 by omega)]
    by_cases hx : i=524287
    · rw [ite_eq_left hx,hx]
      exact h.borde.2.1
    · rw [ite_eq_right hx,h.segundo (i+1) (by omega) (by omega)]
      omega)
  rw [h.segundo 1 (by decide) (by decide),show especial 524287=4194307 by decide] at e
  omega

def pal (i : Nat) := 16*min i 277756 +
  (if 524286≤i then 16 else 0)+(if 524287≤i then 12 else 0)

theorem finales (h : Perfil a) (hr : 5≤r) (hs : r≤42) :
    conv a (K radix 524287) (centro r-1) ≤ 4444236 := by
  have g : ∀ i, i≤524287 → pal i ≤ pal 524287 := by
    intro i hi
    rw [show pal 524287=4444124 by decide]
    unfold pal
    split <;> split <;> omega
  have e := E26.Telescopio.cota a pal (j:=centro r-1) g (by
    intro i hi hn _
    rw [Nat.sub_sub,show 1+i=i+1 by omega]
    by_cases hx : i=524287
    · rw [hx]
      rw [show 524287+1=524288 by decide]
      have hh := h.centroB r hr hs
      rw [show pal 524287=4444124 by decide,show pal (524287-1)=4444112 by decide]
      omega
    · have hh := h.colores r hr hs (i+1) (by omega) (by omega)
      unfold pal
      rw [ite_eq_right (show ¬524286≤i-1 by omega),ite_eq_right (show ¬524287≤i-1 by omega),
        ite_eq_right (show ¬524287≤i by omega)]
      split at hh <;> split <;> omega)
  have hh := h.colores r hr hs 1 (by decide) (by decide)
  rw [ite_eq_left (by decide)] at hh
  rw [show pal 524287=4444124 by decide] at e
  omega

theorem protege {x y z : Nat → Nat} (h : Perfil (ancho x y z)) :
    Proteccion x y z 22544384 524287 := by
  constructor
  · intro j
    rw [junta]
    exact E26.Telescopio.todos h.borde j
  · intro r hr hs
    rw [junta]
    by_cases he : r=2
    · rw [he];exact segunda h
    by_cases hv : r≤4
    · exact primeras h hr hv he
    exact finales h (by omega) hs

#print axioms primeras
#print axioms segunda
#print axioms finales
#print axioms protege
end
end E26.Tramos
