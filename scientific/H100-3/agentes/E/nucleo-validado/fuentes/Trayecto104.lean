import Pasos104
import Operacion104
import Rectangulo104

namespace H22.Pistas104
open H22.Pistas H22.Pistas.Filas

theorem tramoUniforme (k : Nat) (b : H100.Interprete.Banco) (i n : Nat) :
    Anchos.tramo (fun _=>k) b i n=H21.Fichas.tramo k b i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [Anchos.tramo,H21.Fichas.tramo,ih]

theorem filaUniforme (k pc : Nat) (b : H100.Interprete.Banco) :
    Operacion.fila (fun _=>k) pc b=(H21.Fichas.filaEstado k ⟨pc,b⟩).map vNuevo := by
  unfold Operacion.fila Anchos.filaEstado H21.Fichas.filaEstado
  rw [tramoUniforme]

theorem bancoFinal (e p : Nat) :
    Sem.banco4 ⟨0,e,p,0,0⟩=H12.Aristas.inicial e p := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl

private theorem cabeUniforme {s : Estado} {B k : Nat} (hs : Pasos.Cabe B s) (lim : B≤2^(k+1)) :
    Anchos.Cabe (fun _=>k) (Sem.banco4 s) := by
  intro i _
  obtain ⟨a,b,c,d⟩ := hs
  cases i with
  | zero => exact Nat.lt_of_lt_of_le a lim
  | succ i =>
    cases i with
    | zero => exact Nat.lt_of_lt_of_le b lim
    | succ i =>
      cases i with
      | zero => exact Nat.lt_of_lt_of_le c lim
      | succ i =>
        cases i with
        | zero => exact Nat.lt_of_lt_of_le d lim
        | succ i => exact Nat.two_pow_pos _

private theorem primero {B s t} (tr : Pasos.Traza B s t) : Pasos.Cabe B s := by
  cases tr with
  | fin s h => exact h
  | mas h _ _ => exact h

theorem antepone {B s t} (tr : Pasos.Traza B s t) (k : Nat) (lim : B≤2^(k+1)) :
    s.pc<226 →
    (∃ h, Rectangulo.Filas (40*(k+1)) 124 (Operacion.fila (fun _=>k) t.pc (Sem.banco4 t)) h) →
    ∃ h, Rectangulo.Filas (40*(k+1)) 124 (Operacion.fila (fun _=>k) s.pc (Sem.banco4 s)) h := by
  induction tr with
  | fin s _ => intro _ tail; exact tail
  | @mas s t cap pc tr ih =>
    intro q tail
    have hs := cabeUniforme cap lim
    have nt := cabeUniforme (primero tr) lim
    have row := Operacion.preludeCompleto pc q hs nt
    have small := (Operacion.preludeSonido pc q hs row).1
    obtain ⟨h,more⟩ := ih small tail
    have ancho : (Operacion.fila (fun _=>k) s.pc (Sem.banco4 s)).length=40*(k+1) := by
      rw [filaUniforme,List.length_map,H21.Fichas.largoFila]
    exact ⟨h+1,.paso ancho row more⟩

#print axioms antepone
end H22.Pistas104
