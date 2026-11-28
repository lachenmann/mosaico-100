import H2Carga

namespace H2.Candidato
open H100.Circuito H2.Cert
set_option maxHeartbeats 0
set_option maxRecDepth 65536

noncomputable def nodos : Tabla Nodo := h2tabla% "H100-2/agentes/C/shr.json.gz" "nodos"
noncomputable def salidas : Tabla (Nat × Nat) := h2tabla% "H100-2/agentes/C/shr.json.gz" "pares"
def limite := 595 + h2largo% "H100-2/agentes/C/shr.json.gz" "constantes" +
  h2largo% "H100-2/agentes/C/shr.json.gz" "puertas"
noncomputable def circuito (i : Nat) : Nodo := if i < limite then nodos.leer i else .cte 0

noncomputable def filas : Tabla Fila := h2tabla% "H100-2/agentes/E/shr-cert.json" "filas"
noncomputable def indices : Tabla (Nat × Nat) := h2tabla% "H100-2/agentes/E/shr-cert.json" "extremos"
def cantidad := h2largo% "H100-2/agentes/E/shr-cert.json" "filas"

noncomputable def bien (k : Nat) := if k < cantidad then verifica json circuito filas.leer k else true
noncomputable def bienPar (i : Nat) :=
  if i < 424 then indiceOK filas.leer salidas indices.leer limite cantidad i else true

theorem datos : limite = 3064 ∧ cantidad = 2590 := by decide
theorem tablaOrden : todos (fun i => (circuito i).orden i) 12 0 = true := by rfl
theorem tablaPares : todos bienPar 9 0 = true := by rfl
theorem coste : recuento circuito 12 0 = (1073,559,833) := by rfl
theorem costeTotal : 1073+559+833 = 2465 := rfl
theorem ordenado (i : Nat) : (circuito i).orden i = true := by
  by_cases hi : i < limite
  · exact todos_correcto 12 0 i tablaOrden (by omega) (by have := datos.1; omega)
  · simp [circuito, hi, Nodo.orden]

theorem tablaLocal : todos bien 12 0 = true := by rfl

theorem extremos (σ : String → Int) (i : Nat) (hi : i < 424) :
    valor json σ (salidasJSON.leer i).1 = valor circuito σ (salidas.leer i).1 ∧
    valor json σ (salidasJSON.leer i).2 = valor circuito σ (salidas.leer i).2 := by
  apply extremosDe ordenado filas.leer salidas indices.leer limite cantidad _ _ σ i hi
  · intro k hk
    have h := todos_correcto 12 0 k tablaLocal (by omega) (by have := datos.2; omega)
    simpa only [bien, hk, if_true] using h
  · intro k hk
    have h := todos_correcto 9 0 k tablaPares (by omega) (by omega)
    simpa only [bienPar, hk, if_true] using h

theorem sistema (σ : String → Int) : satisface json salidasJSON σ ↔ satisface circuito salidas σ := by
  constructor <;> intro h i hi <;> obtain ⟨a,b⟩ := extremos σ i hi
  · exact a ▸ b ▸ h i hi
  · exact a.symm ▸ b.symm ▸ h i hi

theorem existencial (e p : Int) : admite json salidasJSON e p ↔ admite circuito salidas e p := by
  constructor <;> rintro ⟨w,hw,h⟩
  · exact ⟨w,hw,(sistema _).mp h⟩
  · exact ⟨w,hw,(sistema _).mpr h⟩

theorem universal (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ admite circuito salidas e p :=
  (H12.Universal.teoremaUNI01 e p he hp).trans (existencial e p)

#print axioms coste
#print axioms tablaLocal
#print axioms extremos
#print axioms universal
end H2.Candidato
