import Salida26
namespace E26.Constantes
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Realiza E26.Salida
open H11.Fuente Etapa15
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {c : Clave} {d R W J G X Y gr gd t u C gc Q : Nat}

open E17.Fichas E18.Cinta E21.Concreta E23.Bordes

structure Pos (c : Clave) : Prop where
  theta : 16≤c.theta
  pequena : c.K≤c.theta
  k : 0<c.K
  u : 0<c.U
  e : 0<c.E
  s : 0<c.S

theorem positivas {O : Nat} (f : E22.Selector.Fiel c (tabla M)) (cent : Centro c O)
    (hs : 0<c.S) : Pos c := by
  have rg : Regla (tabla M) .borra (.letra (.libre none)) .borra .cero :=
    .borraSig (Or.inr rfl)
  obtain ⟨j,hj,ho,_,he,_⟩ := f.existe rg
  have hx := f.sub f.vacia
  refine ⟨f.umbral,f.pequena,f.propia f.vacia,?_,?_,hs⟩
  · apply Nat.pos_of_ne_zero
    intro hu
    have hb := ((cent (f.sub hj) f.vacia f.vacia).mp
      (by simp [E22.Selector.localiza,hu])).2.1
    rw [ho,f.e0] at hb
    contradiction
  · apply Nat.pos_of_ne_zero
    intro hE
    have hb := ((cent hx hj f.vacia).mp (by simp [E22.Selector.localiza,hE])).2.1
    rw [he,f.o0] at hb
    contradiction

theorem listaPos : Pos (clave E26.Realiza.realiza) := by
  apply positivas (E23.Puerto.fiel logro.1) logro.2.1
  have h (p : Pesos) : 0<(clave p).S := by
    change 0<65537+131072*p.s+2^p.w
    exact Nat.add_pos_left (Nat.add_pos_left (by decide) _) _
  exact h _

theorem dimensiones :
    b E26.Realiza.realiza=530579433 ∧ L E26.Realiza.realiza=2122317736 ∧
    2^2122317736 < (clave E26.Realiza.realiza).theta ∧
    (clave E26.Realiza.realiza).theta ≤ 2^2122317737 := by
  have m := E23.Puerto.margen logro.1
  have h := (E23.Mascara.tam (show b E26.Realiza.realiza+1≤L E26.Realiza.realiza from
    Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0<2)) 1)
      (Nat.le_of_lt m.hl)) m.ho)
  rw [← m.ht] at h
  rw [logro.2.2] at h
  have hb := (E25.Cajas.constantes (E26.Plan.X (banco base)) (E26.Plan.Y (banco base)) (E26.Plan.Z (banco base))).1
  have hn : (2122317736:Nat)+1=2122317737 := by decide
  rw [hn] at h
  exact ⟨hb,logro.2.2,h⟩

#print axioms positivas
#print axioms listaPos
#print axioms dimensiones
end E26.Constantes
