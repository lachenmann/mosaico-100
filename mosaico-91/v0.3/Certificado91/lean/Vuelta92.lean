import Lectura92

/-!
# Construcción del transporte de MOSAICO-92

Esta dirección emplea una sola longitud de bloque, con R = 2^(w+1).
Se reutilizan los tipos y la codificación de MOSAICO-96.
Adaptado de Vuelta96 (A. Peña y colaboradores).
SPDX-License-Identifier: GPL-3.0-only
-/
namespace Mosaico96.Enlace92
set_option maxHeartbeats 3000000

def peso : List Int → Int
  | [] => 0
  | f::fs => 2-f+2*peso fs

def pares : List Int → List (Int × Int)
  | [] => []
  | f::fs => (f,peso fs)::pares fs

private theorem identidadPeso (fs : List Int) :
    peso fs + valorBits fs + 2 = 2 * ↑(2^fs.length : Nat) := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    rw [peso,valorBits,List.length_cons,Nat.pow_succ]
    omega

private theorem pesoPositivo {fs : List Int} (hb : binaria fs) :
    0 ≤ peso fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    rw [binaria] at hb
    have h := ih hb.2.2
    rw [peso]
    omega

private theorem extraeBits (fs : List Int) : (pares fs).map Prod.fst = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [pares,ih]

private theorem restoCola (R : Int) (fs : List Int) :
    resto R (pares fs) = peso fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [pares,resto,peso,ih,Int.sub_self,Int.mul_zero,Int.sub_zero]

private theorem cabe {R : Int} {fs : List Int} (hb : binaria fs)
    (hR : 2 * ↑(2^fs.length : Nat) ≤ R) :
    admisibles R (pares fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    rw [binaria] at hb
    obtain ⟨hf,ht,hb⟩ := hb
    rw [List.length_cons,Nat.pow_succ] at hR
    have pos := pesoPositivo hb
    have h := (cotas hb).2.1
    have h' := identidadPeso fs
    rw [pares,admisibles]
    refine ⟨hf, by omega, ?_, ih hb (by omega)⟩
    intro e
    have eq := extraeBits fs
    rw [e,List.map_nil] at eq
    exact ⟨ht eq.symm,by rw [← eq]; rfl⟩

/-- El primer dígito recibe la corrección por el único acarreo. -/
theorem construyeEntero {f : Int} {fs : List Int} {R d : Int}
    (hb : binaria (f :: fs)) (hw : fs ≠ [])
    (hr : R = ↑(2^((f :: fs).length+1) : Nat))
    (hd : d = 2*valorBits (f :: fs)) :
    ∃ c : Int, ∃ xs : List (Int × Int),
       0 < c ∧ ((f,c)::xs).map Prod.fst = f::fs ∧
       admisibles R ((f,c)::xs) ∧
       d + 2*resto R ((f,c)::xs) = 0 ∧ d < R := by
  rw [binaria] at hb
  obtain ⟨hf,_,hb⟩ := hb
  have hi := identidadPeso fs
  have pos := pesoPositivo hb
  obtain ⟨_,hv,hs⟩ := cotas hb
  have hh := hs hw
  rw [List.length_cons,Nat.pow_succ,Nat.pow_succ] at hr
  rw [valorBits] at hd
  have e1 := extraeBits fs
  refine ⟨peso fs + 1, pares fs, by omega, ?_, ?_, ?_, by omega⟩
  · rw [List.map_cons,e1]
  · rw [admisibles]
    refine ⟨hf, by omega, ?_, cabe hb (by omega)⟩
    intro he
    rw [he,List.map_nil] at e1
    exact False.elim (hw e1.symm)
  · rw [resto, restoCola,show peso fs + 1 - peso fs = 1 by omega,Int.mul_one]
    omega

#print axioms construyeEntero
end Mosaico96.Enlace92
