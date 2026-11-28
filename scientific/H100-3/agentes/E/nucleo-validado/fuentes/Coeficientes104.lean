import Campos104

namespace H22.Pistas.Coeficientes
open Lean Elab Term H22.Pistas.Campos H21.Producto
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

elab "constantes104%" : term => do
  let src ← IO.FS.readFile "H100-2.2/continuacion-119/prefijo/pistas/candidato-104.json"
  let j ← IO.ofExcept (Json.parse src)
  let arr ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "constantes")).getArr?)
  let ty := Lean.mkConst ``Nat
  let mut xs := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in arr.reverse do
    xs := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty (mkNatLit (←IO.ofExcept v.getNat?)) xs
  return xs

def fisicas : List Nat := constantes104%

theorem identidad : fisicas = [1,2,D^(6*q),mascara D q (fun _ => true),
  C0,Ce,Cs,d2,Ko,Kt,4] := by rfl

#print axioms identidad
end H22.Pistas.Coeficientes
