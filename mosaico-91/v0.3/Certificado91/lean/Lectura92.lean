import Enlace96

/-!
# Lectura de E11 para MOSAICO-92

La media cifra c de C se empareja con el bit f. La recurrencia se
escribe después de dividir la igualdad entera del transporte por dos.
El radio es cualquier potencia de dos mayor que 16. La longitud l del
bloque inicial se recupera durante la inducción y puede ser menor que
la longitud de la palabra.

Adaptado de Lectura96 y Digitos96 (A. Peña y colaboradores).
SPDX-License-Identifier: GPL-3.0-only
-/
namespace Mosaico96.Enlace92
open Mosaico96.Enlace
set_option maxHeartbeats 3000000

def resto (R : Int) : List (Int × Int) → Int
  | [] => 0
  | (f,c)::xs => 2-f+2*c-R*(c-resto R xs)

/-- El término inicial de una cadena de acarreos determina el dato
    binario de todo el bloque. -/
private theorem decideRadio {R z v : Int} {r l : Nat}
    (hr : R = ↑(2^r : Nat)) (hz : -R < 2*z ∧ z ≤ 0)
    (hv : 0 ≤ v ∧ v < ↑(2^l : Nat))
    (he : R+z+v = 2*↑(2^l : Nat)) : z+v = 0 := by
  by_cases h : r ≤ l
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  by_cases h : l+2 ≤ r
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ,Nat.pow_succ] at le
    omega
  have e : r = l+1 := by omega
  rw [e,Nat.pow_succ] at hr
  omega

/-- Cuando z ≥ 0, la longitud efectiva es la del bloque hasta el
    próximo reinicio. Con z = 0 se admite longitud efectiva cero.
    Si z ≤ 0 se recupera el valor de toda la palabra. -/
private theorem bloque {R z : Int} {r : Nat} {xs : List (Int × Int)}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat))
    (hz : -R < 2*z ∧ 2*z < R)
    (ha : admisibles R xs) (hc : resto R xs = z) :
    0 ≤ valor xs ∧
    (0 ≤ z → ∃ l : Nat, valor xs < ↑(2^l : Nat) ∧
       z + valor xs + 2 = 2 * ↑(2^l : Nat)) ∧
    (z ≤ 0 → z + valor xs = 0) := by
  have par : ∃ a : Int, R = 2*a := by
    cases r with
    | zero => simp at hr; omega
    | succ r =>
      refine ⟨↑(2^r : Nat), ?_⟩
      rw [hr,Nat.pow_succ]; omega
  obtain ⟨a,ea⟩ := par
  induction xs generalizing z with
  | nil =>
    rw [resto] at hc
    subst z
    exact ⟨by decide,fun _ => ⟨0, by decide, by decide⟩,fun _ => by decide⟩
  | cons x xs ih =>
    obtain ⟨f,c⟩ := x
    rw [admisibles] at ha
    obtain ⟨bf,bc,_,ha⟩ := ha
    rw [resto] at hc
    let k := c-resto R xs
    have col : 2-f+2*c = z+R*k := by
      dsimp [k]
      omega
    have bk : 0 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_cases h : 0 ≤ k
        · exact h
        have e := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
                    (show 0 ≤ R by omega)
        rw [Int.mul_neg_one] at e
        omega
      · by_cases h : k ≤ 1
        · exact h
        have e := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega)
                    (show 0 ≤ R by omega)
        omega
    have low : 0 ≤ c-k := by
      by_cases h : k = 1
      · rw [h,Int.mul_one] at col
        omega
      omega
    have hz' : -R < 2*(c-k) ∧ 2*(c-k) < R := by omega
    obtain ⟨hv,hs,_⟩ := ih hz' ha (by dsimp [k];omega)
    obtain ⟨l,lt,eq⟩ := hs low
    rw [valor]
    have top : f + 2 * valor xs < ↑(2^(l+1) : Nat) := by rw [Nat.pow_succ]; omega
    refine ⟨by omega,?_⟩
    by_cases h : k=0
    · rw [h,Int.mul_zero] at col
      refine ⟨fun _ => ⟨l+1,top,?_⟩,fun _ => by omega⟩
      rw [Nat.pow_succ]
      omega
    have hk : k=1 := by omega
    rw [hk,Int.mul_one] at col
    have hz0 : z≤0 := by omega
    have e : z + (f + 2 * valor xs) = 0 := by
      apply decideRadio (l:=l+1) hr ⟨hz.1,hz0⟩ ⟨by omega,top⟩
      rw [Nat.pow_succ]
      omega
    refine ⟨fun hz1 => ⟨0,?_,?_⟩,fun _ => e⟩ <;> simp only [Nat.pow_zero,Int.natCast_one] <;> omega

/-- La identidad del residuo admite las mismas cifras y máscara que
    MOSAICO-96, pero el factor de C pasa a ser R-2. -/
theorem identidadResto {R : Nat} {xs : List (Int × Int)} (ha : admisibles R xs) :
    2 * resto R xs =
      (semillas R (xs.map Prod.fst) : Int) - ((R:Int)-2) * (palabra R xs : Int) := by
  induction xs with
  | nil => simp [resto, semillas, palabra]
  | cons a xs ih =>
    obtain ⟨f,c⟩ := a
    rw [admisibles] at ha
    obtain ⟨bf,bc,_,ha⟩ := ha
    have hf : ((4-2*f).toNat : Int) = 4 - 2*f := by omega
    have hc : (c.toNat : Int) = c := by omega
    have h := ih ha
    rw [resto, List.map_cons, semillas, palabra]
    simp only [Int.natCast_add, Int.natCast_mul, hf, hc]
    grind

theorem leeEntero {R d : Int} {r : Nat} {xs : List (Int × Int)}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat)) (hd : 0 < d ∧ d < R)
    (ha : admisibles R xs) (hc : d + 2*resto R xs = 0) :
    d = 2*valor xs := by
  have e := (bloque (z:=resto R xs) hR hr (by omega) ha rfl).2.2 (by omega)
  omega

#print axioms leeEntero
#print axioms identidadResto
end Mosaico96.Enlace92
