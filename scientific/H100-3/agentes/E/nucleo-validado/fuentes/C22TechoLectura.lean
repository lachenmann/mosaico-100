import C22Techo
import H2Operacion
namespace H22.Techo
open H2.FilaE H21.Fichas H21.Lineas
def superior (k m e p i : Nat) := (techo k m e p)[i]?.getD 0

theorem longitud (k m e p : Nat) : (techo k m e p).length=(m+2)*(k+1) := by
  simp only [techo,fila,List.length_cons,List.length_append,normales,List.length_map,
    bloque,longitudPalabra,largoBandas]
  rw [show (m+2)*(k+1)=(m+1)*(k+1)+(k+1) from Nat.succ_mul ..]; omega

theorem lista (k m e p : Nat) : toma ((m+2)*(k+1)) (superior k m e p)=techo k m e p := by
  rw [←longitud k m e p]
  exact deLista _ _

theorem datosTecho (k m e p : Nat) :
    (∀ i, superior k m e p i≤6) ∧ (∀ i, 4<superior k m e p i ↔ i=0) := by
  let b := H12.Aristas.inicial e p
  let x := bloque k (b 0)
  let c := 5+x.1.toNat
  let tail := normales x.2++bandas (tramo k b 1 (m+1))
  have form : techo k m e p=c::tail := rfl
  have bc : x.1.toNat≤1 := by cases x.1 <;> decide
  have lc (z : Nat) (hz : z∈tail) : z≤4 := by
    rcases List.mem_append.mp hz with l|l
    · exact (H2.Escaner.norteNormal _ _ l).2
    · exact (H2.Escaner.norteBanda _ _ l).2
  have sg (i : Nat) : superior k m e p (i+1)≤4 := by
    simp only [superior,form,List.getElem?_cons_succ]
    cases eq : tail[i]? with
    | none => decide
    | some n => exact lc n (List.mem_of_getElem? eq)
  have z : superior k m e p 0=c := by simp [superior,form]
  constructor
  · intro i; cases i with
    | zero => rw [z]; unfold c; omega
    | succ i => have := sg i; omega
  · intro i; cases i with
    | zero => rw [z]; unfold c; omega
    | succ i => have := sg i; omega

theorem lecturaFactor (R k m e p I : Nat)
    (bits : I=valorBits R (k+1) e+R^(k+1)*valorBits R (k+1) p) :
    H11.Balance.pack R ((m+2)*(k+1)) (superior k m e p)=
      H11.Bloques.geometrica (R^(k+1)) (m+2)*(H11.Bloques.geometrica R (k+1)+2)+I+2 := by
  unfold superior
  rw [←longitud k m e p,←packListaInd]
  exact techoFactor R k m e p I bits

#print axioms datosTecho
#print axioms lecturaFactor
end H22.Techo
