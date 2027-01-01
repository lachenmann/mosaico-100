import UnivMaquina
import Fuente

/- MOSAICO-92. Código positivo del programa y especificación del decodificador.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Univ
open H11.Fuente

def traduce : Orden → Instruccion
  | .alto => .halt
  | .inc r j => .inc r j
  | .dec r z p => .dec r z p
  | .out r j => .out r j

def recupera : Instruccion → Orden
  | .halt => .alto
  | .inc r j => .inc r j
  | .dec r z p => .dec r z p
  | .out r j => .out r j

theorem traduce_recupera (I : List Instruccion) :
    (I.map recupera).map traduce = I := by
  induction I with
  | nil => rfl
  | cons i is ih => cases i <;> simp [recupera, traduce, ih]

/-- Unario con cero final y con cola explícita para las concatenaciones. -/
def campoBits : Nat → List Bool → List Bool
  | 0, cola => false :: cola
  | k+1, cola => true :: campoBits k cola

theorem leeCampo (k : Nat) (cola : List Bool) :
    campo (campoBits k cola) = some (k, cola) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [campoBits, campo, ih]

def ordenBits : Orden → List Bool → List Bool
  | .alto, cola => campoBits 0 cola
  | .inc r j, cola => campoBits 1 (campoBits r (campoBits j cola))
  | .dec r z p, cola => campoBits 2 (campoBits r (campoBits z (campoBits p cola)))
  | .out r j, cola => campoBits 3 (campoBits r (campoBits j cola))

theorem leeOrden {n : Nat} (i : Orden) (cola : List Bool) (h : Destinos n i) :
    instruccion n (ordenBits i cola) = some (traduce i, cola) := by
  cases i with
  | alto => rfl
  | inc r j => simp [Destinos] at h; simp [ordenBits, instruccion, leeCampo, guard, h, traduce]
  | dec r z p =>
      simp [Destinos] at h
      simp [ordenBits, instruccion, leeCampo, guard, h.1, h.2, traduce]
  | out r j => simp [Destinos] at h; simp [ordenBits, instruccion, leeCampo, guard, h, traduce]

def cuerpo : Programa → List Bool
  | [] => []
  | i::P => ordenBits i (cuerpo P)

theorem leeCuerpo {n : Nat} (P : Programa) (h : ∀ i ∈ P, Destinos n i) :
    lista n P.length (cuerpo P) = some (P.map traduce) := by
  induction P with
  | nil => rfl
  | cons i P ih =>
      have hi := h i (by simp)
      have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      simp [cuerpo, lista, leeOrden i (cuerpo P) hi, ht]

/-- Se lee la expansión binaria de izquierda a derecha después del primer uno. -/
def bits (e : Nat) : List Bool := (List.range (Nat.log2 e)).reverse.map e.testBit

private theorem bitsPaso (e : Nat) (h : 2 ≤ e) :
    bits e = bits (e/2) ++ [e.testBit 0] := by
  unfold bits
  rw [Nat.log2_def e, ite_eq_left h, List.range_succ_eq_map]
  simp [List.map_reverse, List.map_map, Function.comp_def, Nat.testBit_succ]

def anexa (e : Nat) (b : Bool) : Nat := 2 * e + b.toNat

theorem anexa_ok (e : Nat) (h : 0 < e) (b : Bool) :
    0 < anexa e b ∧ bits (anexa e b) = bits e ++ [b] := by
  have ge : 2 ≤ anexa e b := by unfold anexa; omega
  have div : anexa e b / 2 = e := by cases b <;> simp [anexa] <;> omega
  have low : (anexa e b).testBit 0 = b := by
    cases b with
    | false => apply Nat.mod_two_eq_zero_iff_testBit_zero.mp; simp [anexa]
    | true => apply Nat.mod_two_eq_one_iff_testBit_zero.mp; simp [anexa]
  exact ⟨by omega, by rw [bitsPaso _ ge, div, low]⟩

theorem pliega_ok (xs : List Bool) (e : Nat) (h : 0 < e) :
    0 < xs.foldl anexa e ∧ bits (xs.foldl anexa e) = bits e ++ xs := by
  induction xs generalizing e with
  | nil => simp [h]
  | cons b xs ih =>
      have hb := anexa_ok e h b
      have recu := ih (anexa e b) hb.1
      exact ⟨recu.1, by rw [List.foldl_cons, recu.2, hb.2, List.append_assoc]; rfl⟩

def codigo (P : Programa) : Nat := (campoBits P.length (cuerpo P)).foldl anexa 1

theorem serializa (P : Programa) (h : Admisible P) :
    0 < codigo P ∧ decodifica (codigo P) = some (P.map traduce) := by
  have dato := pliega_ok (campoBits P.length (cuerpo P)) 1 (by decide)
  have hp : 0 < codigo P := dato.1
  have hb : bits (codigo P) = campoBits P.length (cuerpo P) := dato.2
  have hc := congrArg campo hb
  rw [leeCampo] at hc
  simp [bits] at hc
  exact ⟨hp, by simp [decodifica, hp, guard, hc, h.1, leeCuerpo P h.2]⟩

#print axioms serializa
end FJ10.Univ
