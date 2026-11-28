import Operacion104
import Recorrido104
import Pasos104
import A21Historia

namespace H22.Pistas.Historia
open H22.Pistas.Operacion H22.Pistas.Sem H22.Pistas.Filas
open H100.Interprete (Paso Llega)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def entrada (e p : Nat) : Estado := ⟨213,(e+p)*(e+p)+e,0,0,0⟩
def real (e p : Nat) : H100.Interprete.Estado := ⟨0,H12.Aristas.inicial e p⟩

private theorem avanza {s t : Estado} (c : Camino s t) : Camino s (paso t) := by
  induction c with
  | refl => exact .mas (.refl _)
  | mas _ ih => exact .mas ih

private theorem listo (e p : Nat) : banco4 ⟨0,e,p,0,0⟩=H12.Aristas.inicial e p := by
  funext i
  cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> rfl

inductive Invariante (e p : Nat) (k : Nat → Nat) : List Nat → Prop where
  | pre (s : Estado) (origen : Camino (entrada e p) s) (lo : 213≤s.pc) (hi : s.pc<226)
      (cabe : Anchos.Cabe k (banco4 s)) : Invariante e p k (fila k s.pc (banco4 s))
  | maquina (s : H100.Interprete.Estado) (origen : Llega (real e p) s) (hi : s.pc<213)
      (cabe : Anchos.Cabe k s.reg) : Invariante e p k (fila k s.pc s.reg)
  | acepto (ys : List Nat) (evidencia : ∃ b, Llega (real e p) ⟨211,b⟩) : Invariante e p k ys

theorem siguiente {e p k ns ys} (inv : Invariante e p k ns) (row : Barrido 124 ns ys 124) :
    Invariante e p k ys := by
  cases inv with
  | pre s origen lo hi cabe =>
    obtain ⟨lim,cc,eq⟩ := preludeSonido lo hi cabe row
    rw [eq]
    have h := avanza origen
    by_cases alto : 213≤(paso s).pc
    · exact .pre _ h alto lim cc
    · have w := Pasos.llegada (s:=(paso s)) h (by omega)
      rw [w,listo] at cc ⊢
      exact .maquina (real e p) (.id _) (by decide : 0<213) cc
  | maquina s origen hi cabe =>
    rcases pasoHistorico hi cabe row with ⟨t,st,ct,eq⟩|acepta
    · rw [eq]
      exact .maquina t (origen.trans (.mas st (.id _))) (H21.Fichas.pcSiguiente hi st) ct
    · obtain ⟨pc,b⟩ := s; change pc=211 at acepta; subst pc
      exact .acepto _ ⟨b,origen⟩
  | acepto _ h => exact .acepto _ h

theorem porFilas {e p w : Nat} {raw : Nat → Nat} (r : Hileras.Recorrido w raw)
    (k : Nat → Nat) (hc : Anchos.Cabe k (banco4 (entrada e p)))
    (ini : r.filas 1=fila k 213 (banco4 (entrada e p))) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p := by
  have inv (j : Nat) (hj : j+1≤r.h) : Invariante e p k (r.filas (j+1)) := by
    induction j with
    | zero =>
      rw [show 0+1=1 by decide,ini]
      exact .pre (entrada e p) (.refl _) (by decide : 213≤213) (by decide : 213<226) hc
    | succ n ih =>
      have row := r.paso (n+1) (by omega)
      simp only [Nat.add_one_ne_zero,ite_false] at row
      exact siguiente (ih (by omega)) row
  have pos := r.positivo
  have h := inv (r.h-1) (by omega)
  rw [show r.h-1+1=r.h by omega] at h
  have acc := r.acepta
  apply (H21.Fichas.enlaceI e p he hp).mpr
  generalize eq : r.filas r.h=ys at h acc
  cases h with
  | pre s _ lo _ _ =>
    rw [forma,List.head?_cons] at acc
    rcases acc with a|a <;> simp only [Option.some.injEq] at a <;> omega
  | maquina s llega _ _ =>
    rw [forma,List.head?_cons] at acc
    have bit : (cabBit k s.reg).toNat≤1 := by cases cabBit k s.reg <;> decide
    have pc : s.pc=211 := by rcases acc with a|a <;> simp only [Option.some.injEq] at a <;> omega
    obtain ⟨u,b⟩ := s; change u=211 at pc; subst u; exact ⟨b,llega⟩
  | acepto ys evidencia => exact evidencia

#print axioms porFilas
end H22.Pistas.Historia
