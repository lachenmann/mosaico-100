import TestigosNaturales
import MaquinaSimulacion
import BancosIniciales
import AristasDesdeJSON
import MontajeCircuito
import Objetivo

namespace H12.Universal
open H100.Circuito
open H11

theorem correccion (e p : Nat) (he : 0<e) (hp : 0<p) :
    admite json salidasJSON e p → Fuente.Emite e p := by
  intro h
  apply (Maquina.emite_iff_acepta e p he hp).mpr
  rw [bancosIniciales]
  exact Aristas.trayectoriaDelJSON e p he hp h

theorem completitud (e p : Nat) (he : 0<e) (hp : 0<p) :
    Fuente.Emite e p → admite json salidasJSON e p := by
  intro h
  apply Montaje.circuitoDeTrayectoria
  rw [←bancosIniciales]
  exact (Maquina.emite_iff_acepta e p he hp).mp h

theorem teoremaUNI01 : H11.UNI01 :=
  fun e p he hp => ⟨completitud e p he hp,correccion e p he hp⟩

theorem naturalesPositivos (e p : Nat) (he : 0<e) (hp : 0<p) :
    Fuente.Emite e p ↔ ∃ z : Fin 593 → {n : Nat // 0<n}, conTestigos e p z :=
  (teoremaUNI01 e p he hp).trans (cuantificacion e p)

theorem presentacionDeclarativa (e p : Nat) (he : 0<e) (hp : 0<p) :
    Fuente.Emite e p ↔ admite crudo obligaciones e p :=
  (teoremaUNI01 e p he hp).trans (existencial_iff e p).symm

#print axioms correccion
#print axioms completitud
#print axioms teoremaUNI01
#print axioms naturalesPositivos
#print axioms presentacionDeclarativa
end H12.Universal
