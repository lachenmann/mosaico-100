import Lenguaje27
import CintaUniversal

/- Un lenguaje de sistemas sin comparaciones adicionales. El tamaño cuenta
   las operaciones de verificar una asignación, con literales disponibles.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Resultado
open H21.Enunciado M92.AM

structure Sistema where
  n : Nat
  constantes : List Nat
  filas : List FilaA

namespace Sistema

def ancho (S : Sistema) := 2 + S.n + S.constantes.length
def coste (S : Sistema) := S.filas.length
def correcto (S : Sistema) : Prop :=
  S.constantes.all (fun n => decide (0 < n)) = true ∧
  S.filas.all (fun r => decide (r.a < S.ancho ∧ r.b < S.ancho ∧ r.c < S.ancho)) = true

def valor (S : Sistema) (e p : Nat) (y : Fin S.n → Positivo) (i : Nat) : Int :=
  if h₀ : i = 0 then e else if h₁ : i = 1 then p
  else if h : i < 2 + S.n then ((y ⟨i-2, by omega⟩).val : Int)
  else if i < S.ancho then (S.constantes[i-(2+S.n)]?.getD 0 : Nat)
  else 0

def admite (S : Sistema) (e p : Nat) : Prop :=
  ∃ y : Fin S.n → Positivo, cumpleListaA (S.valor e p y) S.filas

def universal (S : Sistema) : Prop :=
  ∀ W, Cinta.CE W → ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0 < p → (W p ↔ S.admite e p)

/-- Comprobar una lista equivale a comprobar cada una de sus ecuaciones. -/
theorem porFilas (v : Nat → Int) (l : List FilaA) :
    cumpleListaA v l ↔ ∀ r ∈ l, cumpleA v r := by
  induction l with
  | nil => simp [cumpleListaA]
  | cons r rs ih => simp [cumpleListaA, ih]

theorem positivos (S : Sistema) (h : S.correcto) {e p : Nat} (he : 0 < e)
    (hp : 0 < p) (y : Fin S.n → Positivo) (i : Nat) (hi : i < S.ancho) :
    0 < S.valor e p y i := by
  unfold valor
  split
  · omega
  split
  · omega
  split
  · exact Int.ofNat_lt.mpr (y _).property
  have hj : i-(2+S.n) < S.constantes.length := by unfold ancho at hi; omega
  have hv := of_decide_eq_true (List.all_eq_true.mp h.1 _ (List.getElem_mem hj))
  rw [List.getElem?_eq_getElem hj]
  exact Int.ofNat_lt.mpr hv

theorem costePorTipo (S : Sistema) :
    S.coste = (S.filas.filter (fun r => r.suma)).length +
              (S.filas.filter (fun r => !r.suma)).length := by
  unfold coste
  induction S.filas with
  | nil => rfl
  | cons r rs ih =>
    cases hr : r.suma <;> simp [hr] <;> omega
end Sistema

def Cota (k : Nat) : Prop :=
  ∃ S : Sistema, S.correcto ∧ S.universal ∧ S.coste ≤ k

end FJ10.Resultado
