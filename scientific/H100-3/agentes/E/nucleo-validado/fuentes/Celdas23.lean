import Campos23

namespace H23.Celdas
open H2.FichasE H21.Producto H22.Campos H23.Campos
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

structure Raster (w N : Nat) (raw : Nat → Nat) (t : Nat → Ficha) : Prop where
  ancho : 0<w
  alto : w≤N
  legal : ∀ i<N, t i ∈ tabla
  horizontal : ∀ i<N, (t i).oeste=if i=0 then 0 else (t (i-1)).este
  vertical : ∀ i<N, (t i).norte=if i<w then raw i else (t (i-w)).sur
  finH : (t (N-1)).este=0
  finV : (t (N-w)).sur=0

theorem deCentros {w N : Nat} (hw : 0<w) (hN : w≤N) (g : Nat → Nat → Bool)
    (top : Nat → Nat)
    (obj : ObservacionesCortas N w M (caraO M ficha) (caraE ficha) (caraN M ficha)
      (caraS ficha) (fun i => tipos q (g i)) top) :
    ∃ j : Nat → Nat, (∀ i<N, tipos q (g i)=[j i]) ∧ Raster w N top (fun i => ficha (j i)) := by
  let xs := fun i => tipos q (g i)
  have pos : 0<N := by omega
  have tam (i : Nat) (hi : i<N) : (xs i).length=1 := by
    have e := (obj i (by omega)).1
    simpa [ventana,hi,xs] using e
  let j := fun i => (xs i).headD 0
  have one (i : Nat) (hi : i<N) : xs i=[j i] := by
    have hi' := tam i hi
    dsimp [j]
    cases a : xs i with
    | nil => simp [a] at hi'
    | cons t ts => simp [a] at hi'; simp [hi']
  have ix (i : Nat) (hi : i<N) : j i<q :=
    (indTipos q (g i)).color _ (show j i∈xs i by rw [one i hi]; simp)
  have vs (a i : Nat) : ventana a N xs i=(if a≤i ∧ i<a+N then [j (i-a)] else []) := by
    unfold ventana; split
    · rename_i hh; rw [one _ (by omega)]
    · rfl
  refine ⟨j,one,hw,hN,?_,?_,?_,?_,?_⟩
  · intro i hi
    have l : j i<tabla.length := by rw [longitud]; exact ix i hi
    simp only [ficha,List.getElem?_eq_getElem l,Option.getD_some]
    exact List.getElem_mem ..
  · intro i hi
    have e := (obj i (by omega)).2.1
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana 1 N xs i)).sum=_ at e
    rw [vs,vs] at e
    have cap := colores.oeste _ (ix i hi)
    by_cases zz : i=0
    · subst i; simp [pos,caraO] at e; simp; omega
    · have aa : 1≤i ∧ i<1+N := by omega
      simp [hi,aa,zz,caraE,caraO] at e ⊢; omega
  · intro i hi
    have e := (obj i (by omega)).2.2
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana w N xs i)).sum+
      ventana 0 w top i=_ at e
    rw [vs,vs] at e
    have cap := colores.norte _ (ix i hi)
    by_cases lt : i<w
    · have aa : ¬(w≤i ∧ i<w+N) := by omega
      simp [hi,aa,lt,caraN,ventana] at e ⊢; omega
    · have aa : w≤i ∧ i<w+N := by omega
      simp [hi,aa,lt,caraN,caraS,ventana] at e ⊢; omega
  · have e := (obj N (Nat.le_refl _)).2.1
    change (List.map _ (ventana 0 N xs N)).sum+(List.map _ (ventana 1 N xs N)).sum=_ at e
    rw [vs,vs] at e
    simpa [show 1≤N by omega,show N<1+N by omega,caraE] using e
  · have e := (obj N (Nat.le_refl _)).2.2
    change (List.map _ (ventana 0 N xs N)).sum+(List.map _ (ventana w N xs N)).sum+_= _ at e
    rw [vs,vs] at e
    simpa [show w≤N ∧ N<w+N by omega,ventana,caraS,show ¬N<w by omega] using e

#print axioms deCentros
end H23.Celdas
