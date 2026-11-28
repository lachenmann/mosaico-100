import Celdas104
namespace H22.Pistas104
open H22.Pistas.Campos H22.Pistas.Celdas H21.Producto H22.Campos
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
attribute [local irreducible] ficha
private theorem vacia : (default : List Nat)=[] := rfl
attribute [local simp] vacia

theorem desdeRaster {w N : Nat} (f j : Nat → Nat) (ix : ∀ i<N, j i<q)
    (r : Raster w N f (fun i=>ficha (j i))) :
    ObservacionesCortas N w M (caraO M ficha) (caraE ficha) (caraN M ficha)
      (caraS ficha) (fun i=>[j i]) f := by
  intro i hi
  have wp := r.ancho
  have wn := r.alto
  by_cases lim : i<N
  · have capO := colores.oeste _ (ix i lim)
    have capN := colores.norte _ (ix i lim)
    have eh := r.horizontal i lim
    have ev := r.vertical i lim
    refine ⟨by simp [ventana,lim],?_,?_⟩
    · by_cases z : i=0
      · subst i
        simp [ventana,lim,caraO] at eh ⊢
        omega
      · have step : 1≤i ∧ i<1+N := by omega
        simp [ventana,lim,step,z,caraO,caraE] at eh ⊢
        omega
    · by_cases corte : i<w
      · have skip : ¬(w≤i ∧ i<w+N) := by omega
        simp [ventana,lim,skip,corte,caraN] at ev ⊢
        omega
      · have step : w≤i ∧ i<w+N := by omega
        simp [ventana,lim,step,corte,caraN,caraS] at ev ⊢
        omega
  · have fin : i=N := by omega
    subst i
    have sh := r.finH
    have sv := r.finV
    simp [ventana,show 1≤N ∧ N<1+N by omega,show w≤N ∧ N<w+N by omega,
      show ¬N<w by omega,caraE,caraS,sh,sv]

#print axioms desdeRaster
end H22.Pistas104
