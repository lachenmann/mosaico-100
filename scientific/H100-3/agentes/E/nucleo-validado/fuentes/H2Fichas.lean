import Interprete
import Lean

namespace H2.FichasE
open H100.Interprete
set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Ficha where
  oeste : Nat
  este : Nat
  norte : Nat
  sur : Nat
  deriving DecidableEq, BEq

-- Pares de salida: estado de continuación, color sur. El cierre produce un
-- segundo par con estado cero sólo cuando la operación ha terminado.
def frontera (h s : Nat) : List (Nat × Nat) :=
  if h=1 ∨ h=4 ∨ h=5 then [(h,s),(0,s)] else [(h,s)]

def espera (modo r : Nat) := 6 + 39*modo + (r-1)

-- Para modos incremento, decremento y prueba de cero respectivamente, se
-- dan por tabulación las seis combinaciones de bit entrante y modo.
def digito : Nat → Nat → Option (Nat × Nat)
  | 0, 0 => some (1,1) | 0, 1 => some (0,2)
  | 1, 0 => some (1,3) | 1, 1 => some (0,1)
  | 2, 0 => some (0,4) | _, _ => none

def comienzo (m r dst b : Nat) : List (Nat × Nat) :=
  let t := if r=0 then digito m b else some (b,espera m r)
  match t with
  | some (v,h) => frontera h (5+2*dst+v)
  | none => []

def cabecera (n : Nat) : List (Nat × Nat) :=
  let b := (n-5)%2
  match programa ((n-5)/2) with
  | some (.inc r j) => comienzo 0 r j b
  | some (.dec r j k) => (comienzo 2 r j b ++ comienzo 1 r k b).eraseDups
  | some (.salta j) => frontera 1 (5+2*j+b)
  | some .acepta => frontera 5 0
  | _ => []

def interior (w n : Nat) : List (Nat × Nat) :=
  let b := (n-1)%2
  let marca := n≥3
  let mantiene (h : Nat) := frontera h n
  let escribe (m : Nat) := match digito m b with
    | some (v,h) => frontera h (n-b+v)
    | none => []
  match w with
  | 0 => []
  | 1 => mantiene 1
  | 2 => if marca then [] else escribe 0
  | 3 => if marca then [] else escribe 1
  | 4 => if marca then mantiene 1 else escribe 2
  | 5 => frontera 5 0
  | w+6 =>
    if marca then
      if w%39=0 then escribe (w/39) else mantiene (w+5)
    else mantiene (w+6)

def casillas (w n : Nat) (xs : List (Nat × Nat)) : List Ficha :=
  xs.map (fun (e,s) => ⟨w,e,n,s⟩)

def esperadas : List Ficha :=
  ((List.range (2*213)).flatMap (fun k => casillas 0 (5+k) (cabecera (5+k)))) ++
  ((List.range 122).flatMap (fun w => (List.range 4).flatMap (fun n =>
    casillas (w+1) (n+1) (interior (w+1) (n+1)))))

private def clave (f : Ficha) := ((f.oeste*512+f.este)*512+f.norte)*512+f.sur
def radix : Nat → List Ficha → List Ficha
  | 0,xs => xs
  | _+1,[] => []
  | _+1,[x] => [x]
  | k+1,x::y::vs =>
    let xs := x::y::vs
    radix k (xs.filter (fun f => !(clave f).testBit k)) ++
      radix k (xs.filter (fun f => (clave f).testBit k))

theorem radix_mem (k : Nat) (xs : List Ficha) (f : Ficha) :
    f ∈ radix k xs ↔ f ∈ xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rcases xs with _|⟨x,_|⟨y,vs⟩⟩
    · rfl
    · rfl
    · simp only [radix,List.mem_append,ih,List.mem_filter]
      cases he : (clave f).testBit k <;> simp [he]

def ordena := radix 36

open Lean Elab Term
elab "fichasH2%" : term => do
  let s ← IO.FS.readFile "H100-2/circuitos/fichas-universales.json"
  let j ← IO.ofExcept (Json.parse s)
  let arr ← IO.ofExcept j.getArr?
  let ty := Lean.mkConst ``Ficha
  let mut acc := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in arr.reverse do
    let xs ← IO.ofExcept v.getArr?
    unless xs.size == 4 do throwError "aridad de ficha"
    let ds ← IO.ofExcept (xs.mapM (fun x => return mkNatLit (←x.getNat?)))
    let f := mkApp4 (Lean.mkConst ``Ficha.mk) ds[0]! ds[1]! ds[2]! ds[3]!
    acc := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty f acc
  return acc

def literal : List Ficha := fichasH2%
theorem numero : literal.length = 1163 := rfl
theorem tabla : literal = ordena esperadas := by rfl
theorem corresponde (t : Ficha) : t ∈ literal ↔ t ∈ esperadas := by
  rw [tabla]
  exact radix_mem 36 esperadas t

#print axioms numero
#print axioms tabla
#print axioms corresponde
end H2.FichasE
