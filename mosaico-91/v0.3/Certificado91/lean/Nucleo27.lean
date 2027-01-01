import Historico27
import Terminal27
import Coste27
namespace E27.Nucleo
open FJ10.Resultado H11.Fuente Etapa15
open E27.Cambio E27.Terminal E27.Formal E26.Constantes E26.Realiza
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000


theorem exacta : Exacta Filas := by
  intro a b J hj ha
  exact (E27.Terminal.equiv (a:=a) (b:=b) (J:=J) (by omega) (by omega)).trans
    (E27.Historico.ajuste hj ha)

theorem literal {i p : Nat} (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ Tabla (E23.Puerto.clave E26.Realiza.realiza) Filas (2*q i) p :=
  E27.Cambio.equivalencia exacta hi hp

theorem universal (W : Nat → Prop) (hw : FJ10.Cinta.CE W) :
    ∃ e : Nat, 0<e ∧ ∀ p : Nat, 0<p →
      (W p ↔ Tabla (E23.Puerto.clave E26.Realiza.realiza) Filas e p) := by
  obtain ⟨i,hi,h⟩ := FJ10.Cinta.universal W hw
  exact ⟨2*q i,Nat.mul_pos (by decide) (qpos i),fun p hp => (h p hp).trans (literal hi hp)⟩

#print axioms exacta
#print axioms literal
#print axioms universal
end E27.Nucleo
