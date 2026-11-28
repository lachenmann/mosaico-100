import Trama21
import Coordenadas21

namespace H21.Rect
open H2.FichasE H21.Fichas H21.Coordenadas H21.Lineas H21.Trama H21.Producto

theorem desdeTrama {b h q : Nat} {top : Nat → Nat} (hb : 0<b) (hh : 0<h)
    (tab : Nat → Ficha) (exh : ∀ f∈literal, ∃ j<q, tab j=f)
    (t : Trama b h (toma b top) (List.replicate b 0)) :
    ∃ j, Baldosas q b h tab top j := by
  classical
  let num := fun f => if h : f∈literal then (exh f h).choose else 0
  have d (f) (hf : f∈literal) : num f<q ∧ tab (num f)=f := by
    simpa only [num,dif_pos hf] using (exh f hf).choose_spec
  let j := fun r i => num (t.color r i)
  have eq (r i : Nat) (hr : r<h) (hi : i<b) : tab (j r i)=t.color r i :=
    (d _ (t.dentro r hr i hi)).2
  refine ⟨j,?_,?_,?_,?_,?_,?_,?_⟩
  · intro r hr i hi; exact (d _ (t.dentro r hr i hi)).1
  · intro r hr i hi
    rw [eq r i hr hi]
    constructor
    · intro z; by_cases hn : i=0
      · exact hn
      · exact False.elim (t.intPos r hr i hi (by omega) z)
    · rintro rfl; exact (t.oeste r hr 0 hb).trans (t.izq r hr)
  · intro r hr i hi
    rw [eq _ _ hr hi,eq _ _ hr (by omega),t.oeste _ hr _ hi,t.este _ hr _ (by omega)]
  · intro r hr
    rw [eq _ _ hr (by omega),t.este _ hr _ (by omega),show b-1+1=b by omega,t.der _ hr]
  · intro i hi
    rw [eq _ _ hh hi]
    exact punto b ((t.norte 0 hh).trans t.primero) i hi
  · intro r hr i hi
    rw [eq _ _ hr hi,eq _ _ (by omega) hi]
    exact punto b ((t.norte _ hr).trans (t.sur r (by omega)).symm) i hi
  · intro i hi
    rw [eq _ _ (by omega) hi]
    have fin := t.sur (h-1) (by omega)
    rw [show h-1+1=h by omega] at fin
    exact punto b ((fin.trans t.ultimo).trans (constante b 0).symm) i hi

theorem deBaldosas {b h q : Nat} {top : Nat → Nat} (hb : 0<b) (hh : 0<h)
    {tab : Nat → Ficha} (per : ∀ j<q,tab j∈literal) {j : Nat → Nat → Nat}
    (t : Baldosas q b h tab top j) : Nonempty (Trama b h (toma b top) (List.replicate b 0)) := by
  let f := fun r i => tab (j r i)
  let borde := fun r i => if i<b then (f r i).oeste else 0
  let corte := fun r => if r=0 then toma b top else toma b (fun i => (f (r-1) i).sur)
  have ultimo : corte h=List.replicate b 0 := by
    simp only [corte,if_neg (Nat.ne_of_gt hh),←constante b 0]
    exact ext b (fun i hi => t.final i hi)
  refine ⟨⟨f,borde,corte,by simp [corte],ultimo,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro r hr i hi; exact per _ (t.cota _ hr _ hi)
  · intro r hr; simpa only [borde,if_pos hb] using (t.marca _ hr _ hb).mpr rfl
  · intro r hr; simp [borde]
  · intro r hr i hi hp z; exact (Nat.ne_of_gt hp) ((t.marca r hr i hi).mp z)
  · intro r hr i hi; simp [borde,hi]
  · intro r hr i hi
    by_cases inside : i+1<b
    · simpa only [borde,if_pos inside] using (t.lado _ hr _ inside).symm
    · simp only [borde,if_neg inside]
      have z : i=b-1 := by omega
      rw [z]; exact t.finaliza _ hr
  · intro r hr
    cases r with
    | zero => simp only [corte,if_true]; exact ext b (fun i hi => t.inicial _ hi)
    | succ r => simp only [corte,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
                exact ext b (fun i hi => t.bajo r hr i hi)
  · intro r hr
    simp only [corte,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]

theorem desdeMarcadas {b h q : Nat} {top : Nat → Nat} (hb : 0<b) (hh : 0<h)
    (tab : Nat → Ficha) (exh : ∀ f∈literal,∃ j<q,tab j=f)
    (his : FilasMarcadas h (toma b top) (List.replicate b 0)) :
    ∃ j, Tablero q b h tab top j := by
  obtain ⟨t⟩ := deMarcadas his b (largo ..)
  obtain ⟨j,z⟩ := desdeTrama hb hh tab exh t
  exact ⟨_,enrolla hb hh z⟩

theorem aHistoria {b h q : Nat} {top : Nat → Nat} (hb : 0<b) (hh : 0<h)
    {tab : Nat → Ficha} (per : ∀ j<q,tab j∈literal)
    (hj : ∃ j,Tablero q b h tab top j) :
    Filas h (toma b top) (List.replicate b 0) := by
  obtain ⟨j,t⟩ := hj
  obtain ⟨z⟩ := deBaldosas hb hh per (despliega hb hh t)
  exact aFilas z

#print axioms desdeMarcadas
#print axioms aHistoria
end H21.Rect
