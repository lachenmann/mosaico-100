import Ida27
import Vuelta27
import Tipos27

namespace E27.Terminal
open H100.H22B H23.Puerto

theorem generales {a m J : Nat} (hm : 1<m) (hj : 1<J) :
    Filas a m J ↔ ∃ d : Datos29, Pos29 d ∧ Eqs102 (a:Int) (m:Int) (J:Int) d := by
  rw [conversion]
  exact ⟨proyecta,levanta (by omega) (by omega)⟩

theorem equiv {a b J : Nat} (ha : 1<a) (hj : 1<J) :
    Filas a (a+2*b) J ↔ ∃ d : Datos29, Pos29 d ∧ Eqs102 (a:Int) ((a+2*b:Nat):Int) (J:Int) d :=
  generales (by omega) hj

theorem desfase {a b J : Nat} (ha : 1<a) (hj : 1<J) :
    Filas a (a+2*b) J ↔ ∃ d : Datos29, Literal102 (a-1) b (J:Int) d := by
  rw [equiv ha hj]
  unfold Literal102
  rw [show a-1+1=a by omega,show a-1+2*b+1=a+2*b by omega]

#print axioms generales
#print axioms equiv
#print axioms desfase
end E27.Terminal
