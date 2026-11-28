import C22Campos
import H2Fichas
import Lean

namespace H23.Campos
open Lean Elab Term H2.FichasE H21.Producto H11.Balance
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

elab "tablaH23%" : term => do
  let src ← IO.FS.readFile "H100-2.3/via-a/fichas-102.json"
  let arr ← IO.ofExcept ((← IO.ofExcept (Json.parse src)).getArr?)
  let ty := Lean.mkConst ``Ficha
  let mut xs := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in arr.reverse do
    let f ← IO.ofExcept v.getArr?
    unless f.size==4 do throwError "aridad inválida"
    let c ← IO.ofExcept (f.mapM (fun x => return mkNatLit (←x.getNat?)))
    let t := mkApp4 (Lean.mkConst ``Ficha.mk) c[0]! c[1]! c[2]! c[3]!
    xs := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty t xs
  return xs

def tabla : List Ficha := tablaH23%
abbrev q : Nat := 1289
abbrev M : Nat := 461
abbrev D : Nat := 2^22
theorem longitud : tabla.length=q := by rfl
def ficha (j : Nat) := tabla[j]?.getD ⟨0,0,0,0⟩
def acotada (t : Ficha) := decide (t.oeste≤M ∧ t.este≤M ∧ t.norte≤M ∧ t.sur≤M)
theorem todas : tabla.all acotada=true := by decide
theorem colores : Colores q M ficha := by
  have h {j : Nat} (hj : j<q) :
      (ficha j).oeste≤M ∧ (ficha j).este≤M ∧ (ficha j).norte≤M ∧ (ficha j).sur≤M := by
    have hl : j<tabla.length := by rwa [longitud]
    have mem : ficha j∈tabla := by
      simp only [ficha,List.getElem?_eq_getElem hl,Option.getD_some]
      exact List.getElem_mem ..
    exact of_decide_eq_true (List.all_eq_true.mp todas _ mem)
  exact ⟨by decide,fun _ hj => (h hj).1,fun _ hj => (h hj).2.1,
     fun _ hj => (h hj).2.2.1,fun _ hj => (h hj).2.2.2⟩

def C0 := col D q (q-1) (fun _ => 1)+col D q (3*q-1) (caraO M ficha)+
    col D q (5*q-1) (caraN M ficha)
def Ce := col D q (3*q-1) (caraE ficha)
def Cs := col D q (5*q-1) (caraS ficha)
def d2 := D^(5*q-1)
def Ko := tres D q (D-1) (D-1) (D-1)
def Kt := tres D q 1 M M

theorem producto (r b N : Nat) (hb : 0<b) (sel : Nat → List Nat) (top : Nat → Nat)
    (hs : ∀ i<N, Indices q (sel i)) (ht : ∀ i<b, top i≤M)
    (hr : D^(6*q)≤2^r) :
    let R := 2^r
    let X := pack R N (fun i => eleccion D (sel i))
    let Y := X*(C0+R*Ce+R^b*Cs)+d2*pack R b top
    Y &&& (Ko*H11.Bloques.geometrica R (N+1))=Kt*H11.Bloques.geometrica R N ↔
      H22.Campos.ObservacionesCortas N b M (caraO M ficha) (caraE ficha)
        (caraN M ficha) (caraS ficha) sel top :=
  H22.Campos.observaPrefijo 22 r q M N b hb _ _ _ _ sel top
    (colorLimites colores) hs ht (by decide) hr

#print axioms colores
#print axioms producto
end H23.Campos
