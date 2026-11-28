import Prefijo
import PrefijoLectura

namespace H12.Prefijo
open H100.Circuito

theorem lecturaPuertos (σ : String → Int) :
    V σ 3098 = hornerZ (V σ 3) 0 (secI σ) ∧
    V σ 3274 = hornerZ (V σ 3) (fprohib σ*V σ 522) (secD σ) :=
  ⟨(puertos σ).1.symm.trans (lecturaFormulas σ).1, (puertos σ).2.symm.trans (lecturaFormulas σ).2⟩

theorem json_perfil (σ : String → Int) :
    (∀ i < 378, V σ (salidasJSON.leer i).1 = V σ (salidasJSON.leer i).2) ↔ Perfil σ :=
  (prefijo_iff σ).symm.trans (perfil_iff σ)

#print axioms json_perfil
#print axioms lecturaPuertos
end H12.Prefijo
