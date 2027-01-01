import Producto25
namespace E25.Maximo
open E25.Arrastre E25.Producto E25.Ventanas E25.Cajas
open E22.Cifras E23.Sub E24.Forma Mosaico96.Enlace
variable {x y z : Nat → Nat} {u v t l n : Nat}
set_option maxHeartbeats 900000

theorem mono (h : parte v u) (a : Nat → Nat) (j : Nat) :
    conv a u j ≤ conv a v j := by
  induction j generalizing u v with
  | zero =>
    have hv := Nat.mod_add_div v radix
    have hh := separaD (D:=radix) (a:=23) (l:=v%radix) (h:=v/radix)
      (by decide) (Nat.mod_lt _ (by decide)) (x:=u) (by rwa [hv])
    simp only [conv]
    exact Nat.mul_le_mul_right _ hh.1
  | succ j ih =>
    have hv := Nat.mod_add_div v radix
    have hh := separaD (D:=radix) (a:=23) (l:=v%radix) (h:=v/radix)
      (by decide) (Nat.mod_lt _ (by decide)) (x:=u) (by rwa [hv])
    rw [conv,conv]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hh.1) (ih hh.2)

theorem maximo (x y z : Nat → Nat) (l : Nat)
    (hu : parte (K radix n) u) (hv : parte (K radix n) v) (ht : parte (K radix n) t)
    (j : Nat) :
    bruto x y z l u v t j ≤ bruto x y z l (K radix n) (K radix n) (K radix n) j :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (mono hu _ j) (mono hv _ j))
    (mono ht _ j)) (mono ht _ j)

structure Proteccion (x y z : Nat → Nat) (l n : Nat) : Prop where
  todos : ∀ j, bruto x y z l (K radix n) (K radix n) (K radix n) j≤42402024
  antes : ∀ r, 1≤r → r≤42 →
    bruto x y z l (K radix n) (K radix n) (K radix n) (centro r-1)≤4444236

theorem seguridad (hx : Columna x) (hy : Columna y) (hz : Columna z)
    (hl : 0<l) (hp : Proteccion x y z l n)
    (hu : parte (K radix n) u) (hv : parte (K radix n) v) (ht : parte (K radix n) t) :
    Seguridad (bruto x y z l u v t) := by
  refine ⟨?_,fun i => Nat.le_trans (maximo x y z l hu hv ht i) (hp.todos i),
    fun r a b => Nat.le_trans (maximo x y z l hu hv ht _) (hp.antes _ a b)⟩
  have hi := (separaD (D:=radix) (a:=23) (l:=7) (h:=unos radix n)
      (by decide) (by decide) ht).1
  refine ⟨t%radix,hi,?_⟩
  simp [bruto,conv,pulso,hx.ini,hy.ini,hz.ini,show 0≠l by omega,Nat.mul_comm]

#print axioms mono
#print axioms maximo
#print axioms seguridad
end E25.Maximo
