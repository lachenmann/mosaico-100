import C22Campos
namespace H22.Celdas
open H21.Producto H22.Campos H22.Prefijo H2.FichasE
set_option maxHeartbeats 3000000
/-- De las tres cifras centrales observadas hasta el sitio N se extraen
índices legales y las premisas de recuperación de la primera aceptación. -/
theorem deCentros {q b N M : Nat} (hb : 0<b) (hbN : b≤N) {tab : Nat → Ficha}
    {top : Nat → Nat} (H : Colores q M tab) (g : Nat → Nat → Bool)
    (legal : ∀ j<q, tab j∈literal) (can : ∀ i<b, 4<top i ↔ i=0)
    (obj : ObservacionesCortas N b M (caraO M tab) (caraE tab) (caraN M tab) (caraS tab)
      (fun i => tipos q (g i)) top) :
    ∃ js : Nat → Nat, (∀ i<N, tipos q (g i)=[js i]) ∧
      Observado N b top (fun i => tab (js i)) := by
  let xs := fun i => tipos q (g i)
  have pos : 0<N := by omega
  have tam (i : Nat) (hi : i<N) : (xs i).length=1 := by
    have e := (obj i (by omega)).1
    simpa [ventana,hi,xs] using e
  let j := fun i => (xs i).headD 0
  have singleton (i : Nat) (hi : i<N) : xs i=[j i] := by
    have hi' := tam i hi
    dsimp [j]
    cases a : xs i with
    | nil => simp [a] at hi'
    | cons t ts => simp [a] at hi'; simp [hi']
  have mem (i : Nat) (hi : i<N) : j i∈xs i := by rw [singleton i hi]; simp
  have id (i : Nat) (hi : i<N) : j i<q := (indTipos q (g i)).color _ (mem i hi)
  have vs (a i : Nat) : ventana a N xs i=
      (if a≤i ∧ i<a+N then [j (i-a)] else []) := by
    unfold ventana; split
    · rename_i hh; rw [singleton _ (by omega)]
    · rfl
  have horiz (i : Nat) (hi : i<N) : (tab (j i)).oeste=
      (if i=0 then 0 else (tab (j (i-1))).este) := by
    have e := (obj i (by omega)).2.1
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana 1 N xs i)).sum=_ at e
    rw [vs,vs] at e
    have cap := H.oeste _ (id i hi)
    by_cases ze : i=0
    · subst i; simp [pos, caraO] at e; simp; omega
    · have aa : 1≤i ∧ i<1+N := by omega
      simp [hi,aa,ze,caraE,caraO] at e ⊢; omega
  have vert (i : Nat) (hi : i<N) : (tab (j i)).norte=
      (if i<b then top i else (tab (j (i-b))).sur) := by
    have e := (obj i (by omega)).2.2
    change (List.map _ (ventana 0 N xs i)).sum+(List.map _ (ventana b N xs i)).sum+
      ventana 0 b top i=_ at e
    rw [vs,vs] at e
    have cap := H.norte _ (id i hi)
    by_cases ht : i<b
    · have aa : ¬(b≤i ∧ i<b+N) := by omega
      simp [hi,aa,ht,caraN,ventana] at e ⊢; omega
    · have aa : b≤i ∧ i<b+N := by omega
      simp [hi,aa,ht,caraN,caraS,ventana] at e ⊢; omega
  refine ⟨j,singleton,hbN,hb,can,fun i hi => legal _ (id i hi),horiz,vert,?_⟩
  have e := (obj N (Nat.le_refl _)).2.2
  change (List.map _ (ventana 0 N xs N)).sum+(List.map _ (ventana b N xs N)).sum+_= _ at e
  rw [vs,vs] at e
  have previous : b≤N ∧ N<b+N := by omega
  simpa [previous,ventana,caraS,show ¬N<b by omega] using e

#print axioms deCentros
end H22.Celdas
