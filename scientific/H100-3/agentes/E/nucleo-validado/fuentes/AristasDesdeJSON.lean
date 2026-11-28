import AristasExtremos
import PrefijoEnlace

namespace H12.Aristas
open H100.Circuito

theorem paqueteDelJSON (e p : Nat) (he : 0<e) (hp : 0<p) (w : Fin 593 → Int)
    (hw : ∀ j, 0 < w j) (cs : satisface json salidasJSON (Corte.Asignacion e p w)) :
    let σ := Corte.Asignacion (e:Int) (p:Int) w
    ∃ d n, Paquete e p d n (leeM σ) (leeX σ 0) (leeX σ 1) (leeX σ 2) := by
  let σ := Corte.Asignacion (e:Int) (p:Int) w
  exact paqueteDeExtremos e p he hp w hw cs
    ((Prefijo.json_perfil σ).mp (fun i hi => cs i (by omega))) (Prefijo.puertos σ)

theorem trayectoriaDelJSON (e p : Nat) (he : 0<e) (hp : 0<p)
    (h : admite json salidasJSON (e:Int) (p:Int)) :
    ∃ b, H100.Interprete.Llega ⟨0,inicial e p⟩ ⟨211,b⟩ := by
  obtain ⟨w,hw,cs⟩ := h
  obtain ⟨_,_,paq⟩ := paqueteDelJSON e p he hp w hw cs
  exact trayectoriaDePaquete paq

#print axioms paqueteDelJSON
#print axioms trayectoriaDelJSON
end H12.Aristas
