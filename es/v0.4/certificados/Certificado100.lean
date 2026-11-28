import ModeloFis100
import LecturaSem23
import CompletaSem23
import Emision23

namespace H23.Terminal
open H100.Circuito H21.Enunciado H11.Fuente

theorem emision (e p : Nat) (he : 0<e) (hp : 0<p) :
    Emite e p ↔ ∃ w : Fin 45 → Positivo, Fisico100.satisface e p w := by
  rw [←Fisico100.modeloFisico]
  constructor
  · intro h
    obtain ⟨w,N,j,r,queda,dat,cota⟩ := Semilla.completoGlobal he hp h
    exact Mosaico.aModelo he hp j r queda dat cota
  · rintro ⟨x,hx⟩
    obtain ⟨w,N,j,r,dat⟩ := Mosaico.deModelo hx
    exact Semilla.sonidoSemilla he hp j r dat

theorem certificado :
    (∀ e p : Nat, 0<e → 0<p → (Emite e p ↔ ∃ w : Fin 45 → Positivo,
       ∀ i : Fin 28, let z := Fisico100.pares.leer i.val
                     let σ := Fisico100.asigna e p (fun j=>((w j).val:Int))
                     valor Fisico100.dag σ z.1=valor Fisico100.dag σ z.2)) ∧
    todos (fun i => (Fisico100.dag i).orden i) 8 0=true ∧
    recuento Fisico100.dag 8 0=(28,16,56) ∧
    (let n := recuento Fisico100.dag 8 0; n.1+n.2.1+n.2.2≤100) := by
  refine ⟨emision,Fisico100.orden,Fisico100.coste,?_⟩
  rw [Fisico100.coste] <;> decide

#print axioms emision
#print axioms certificado
end H23.Terminal
