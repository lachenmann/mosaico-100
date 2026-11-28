import Aristas
import MaquinaBanco

namespace H12

theorem bancosIniciales (e p : Nat) :
    Maquina.banco (Maquina.inicial e p) = Aristas.inicial e p := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      change Maquina.banco (Maquina.inicial e p) (i+2) = 0
      simp only [Maquina.banco,Maquina.inicial]
      split <;> first | rfl | omega

#print axioms bancosIniciales
end H12
