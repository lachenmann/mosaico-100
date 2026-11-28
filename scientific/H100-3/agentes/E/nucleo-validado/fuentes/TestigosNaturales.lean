import Circuito

namespace H12.Universal
open H100.Circuito

/-- Cada coordenada es estrictamente positiva por el tipo. Los pares son los 424 pares originales. -/
def conTestigos (e p : Nat) (z : Fin 593 → {n : Nat // 0<n}) : Prop :=
  satisface json salidasJSON (fun x => vector e p (fun i => ((z i).val:Int)) (indice.buscar x))

theorem cuantificacion (e p : Nat) :
    admite json salidasJSON e p ↔ ∃ z : Fin 593 → {n : Nat // 0<n}, conTestigos e p z := by
  constructor
  · rintro ⟨w,hw,c⟩
    let z (j : Fin 593) : {n : Nat // 0<n} := ⟨(w j).toNat,by have := hw j; omega⟩
    refine ⟨z,?_⟩
    have eq : (fun j => ((z j).val:Int))=w := funext (fun j =>
      Int.toNat_of_nonneg (Int.le_of_lt (hw j)))
    unfold conTestigos
    rw [eq]
    exact c
  · rintro ⟨z,c⟩
    exact ⟨_,fun j => (Int.ofNat_lt).mpr (z j).property,c⟩

#print axioms cuantificacion
end H12.Universal
