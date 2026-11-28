import Circuito
import Fuente

namespace H11
open H100.Circuito

-- Proposición precisa cuya mecanización integral se está auditando.
def UNI01 : Prop := ∀ e p : Nat, 0<e → 0<p →
  (Fuente.Emite e p ↔ admite json salidasJSON (e : Int) (p : Int))

-- El transporte concreto del cuantificador existencial es incondicional.
-- Esta equivalencia de obligaciones NO afirma ninguno de sus dos miembros.
theorem mismaObligacion : UNI01 ↔
    ∀ e p : Nat, 0<e → 0<p →
      (Fuente.Emite e p ↔ admite crudo obligaciones (e : Int) (p : Int)) := by
  constructor
  · intro h e p he hp
    exact (h e p he hp).trans (existencial_iff ..).symm
  · intro h e p he hp
    exact (h e p he hp).trans (existencial_iff ..)

#print axioms mismaObligacion
end H11
