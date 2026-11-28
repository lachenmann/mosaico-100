import Celdas23
import Semilla23

namespace H23.Enlace
open H23.Campos H23.Celdas
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem fichaIgual {j : Nat} (h : j<q) : ficha j=Semilla.fichaNueva j := by
  exact Semilla.selLiteral h

theorem aSemilla {w N : Nat} (j : Nat→Nat) (ind : ∀ i<N,j i<q)
    (r : Raster w N (fun _=>0) (fun i=>ficha (j i))) : Semilla.Raster0 w N j := by
  refine ⟨r.ancho,r.alto,ind,?_,?_,?_,?_⟩
  · intro i hi
    have h := r.horizontal i hi
    rw [fichaIgual (ind i hi),fichaIgual (ind (i-1) (by omega))] at h
    exact h
  · intro i hi
    have h := r.vertical i hi
    rw [fichaIgual (ind i hi),fichaIgual (ind (i-w) (by omega))] at h
    exact h
  · have h := r.finH
    rw [fichaIgual (ind (N-1) (by have := r.ancho; have := r.alto; omega))] at h
    exact h
  · have h := r.finV
    rw [fichaIgual (ind (N-w) (by have := r.ancho; have := r.alto; omega))] at h
    exact h

theorem deSemilla {w N : Nat} (j : Nat→Nat) (r : Semilla.Raster0 w N j) :
    Raster w N (fun _=>0) (fun i=>ficha (j i)) := by
  obtain ⟨hw,hn,ind,hor,ver,finH,finV⟩ := r
  refine ⟨hw,hn,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h : j i<tabla.length := by rw [longitud]; exact ind i hi
    simp only [ficha,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.getElem_mem ..
  · intro i hi
    rw [fichaIgual (ind i hi),fichaIgual (ind (i-1) (by omega))]
    exact hor i hi
  · intro i hi
    rw [fichaIgual (ind i hi),fichaIgual (ind (i-w) (by omega))]
    exact ver i hi
  · rw [fichaIgual (ind (N-1) (by omega))]
    exact finH
  · rw [fichaIgual (ind (N-w) (by omega))]
    exact finV
end H23.Enlace
