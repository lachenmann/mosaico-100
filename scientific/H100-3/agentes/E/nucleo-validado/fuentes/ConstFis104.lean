import Lean

namespace H22.Pistas104.Constantes
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

elab "valores104%" : term => do
  let src ← IO.FS.readFile "H100-2.2/continuacion-119/prefijo/pistas/candidato-104.json"
  let j ← IO.ofExcept (Json.parse src)
  let arr ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "constantes")).getArr?)
  let ty := Lean.mkConst ``Nat
  let mut xs := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in arr.reverse do
    xs := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty (mkNatLit (←IO.ofExcept v.getNat?)) xs
  return xs

def fisicas : List Nat := valores104%

def umbral : Nat := fisicas[2]!
def K : Nat := fisicas[3]!
def C0 : Nat := fisicas[4]!
def Ce : Nat := fisicas[5]!
def Cs : Nat := fisicas[6]!
def d2 : Nat := fisicas[7]!
def Ko : Nat := fisicas[8]!
def Kt : Nat := fisicas[9]!
end H22.Pistas104.Constantes
