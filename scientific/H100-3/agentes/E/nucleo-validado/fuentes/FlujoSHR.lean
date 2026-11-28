import Poda
import H2Candidato

namespace H2.FlujoSHR
open H2.Poda H100.Circuito
set_option maxHeartbeats 0
set_option maxRecDepth 16384

noncomputable def nodos : Tabla Nodo := leerPoda% "H100-2/circuitos/flujo-shr.json" "nodos"
def longitud : Nat := leerPoda% "H100-2/circuitos/flujo-shr.json" "tam"
noncomputable def circuito := dag nodos longitud
noncomputable def salidas : Tabla (Nat × Nat) := leerPoda% "H100-2/circuitos/flujo-shr.json" "salidas"
noncomputable def mapa : Tabla Nat := leerPoda% "H100-2/circuitos/flujo-shr-mapa.json" "mapa"
noncomputable def puerta (i : Nat) := if i<longitud then
  valida circuito H2.Candidato.circuito mapa.leer i else true
noncomputable def par (i : Nat) := if i<423 then parOK salidas H2.Candidato.salidas mapa.leer longitud i else true

theorem puertas : todos puerta 12 0=true := by rfl
theorem pares : todos par 9 0=true := by rfl

theorem extremos (σ : String → Int) (i : Nat) (hi : i<423) :
    valor circuito σ (salidas.leer i).1=valor json σ (salidasJSON.leer (saltar i)).1 ∧
    valor circuito σ (salidas.leer i).2=valor json σ (salidasJSON.leer (saltar i)).2 := by
  have hc : longitud≤4096 := by decide
  have hv (a : Nat) (ha : a<longitud) : valida circuito H2.Candidato.circuito mapa.leer a=true := by
    have h := todos_correcto 12 0 a puertas (by omega) (by change a<4096; omega)
    simpa [puerta,ha] using h
  have hp (a : Nat) (ha : a<423) : parOK salidas H2.Candidato.salidas mapa.leer longitud a=true := by
    have h := todos_correcto 9 0 a pares (by omega) (by change a<512; omega)
    simpa [par,ha] using h
  obtain ⟨x,y⟩ := ladosPodados hv hp σ i hi
  obtain ⟨u,v⟩ := H2.Candidato.extremos σ (saltar i) (by unfold saltar; split <;> omega)
  exact ⟨x.trans u.symm, y.trans v.symm⟩

theorem universal (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ admite423 circuito salidas e p :=
  H2.Poda.universal circuito salidas extremos e p he hp

theorem coste : recuento circuito 12 0=(908,559,833) := by rfl
theorem despues (i : Nat) (h : 4096≤i) : circuito i=.cte 0 := by
  have hn : longitud≤4096 := by decide
  simp [circuito,dag,show ¬i<595 by omega,show ¬i<longitud by omega]

#print axioms puertas
#print axioms pares
#print axioms coste
#print axioms universal
end H2.FlujoSHR
