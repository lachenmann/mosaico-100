import Lean

namespace H100AMV1E
open Lean Elab Term
set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Fila where
  suma : Bool
  a : Nat
  b : Nat
  c : Nat

structure Puerta where
  suma : Bool
  a : Nat
  b : Nat

private def listaE (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) ty x acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) ty)

elab "datosAME% " sel:str : term => do
  let am ← IO.ofExcept (Json.parse (← IO.FS.readFile "H100-3/agentes/B/MOSAICO-100-AM.json"))
  let v1 ← IO.ofExcept (Json.parse (← IO.FS.readFile "H100-3/agentes/E/MOSAICO-100-AM-v1.json"))
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) nat nat
  if sel.getString=="filas" then
    let arr ← IO.ofExcept ((← IO.ofExcept (am.getObjVal? "ecuaciones_aritmeticas")).getArr?)
    let xs ← arr.mapM fun r => do
      let op ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "operacion")).getStr?)
      unless op=="+" || op=="*" do throwError "Operador no aritmético AM"
      let a ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "a")).getNat?)
      let b ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "b")).getNat?)
      let c ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "c")).getNat?)
      return mkApp4 (Lean.mkConst ``Fila.mk) (Lean.mkConst (if op=="+" then ``Bool.true else ``Bool.false)) (mkNatLit a) (mkNatLit b) (mkNatLit c)
    return listaE (Lean.mkConst ``Fila) xs
  if sel.getString=="paresAM" then
    let arr ← IO.ofExcept ((← IO.ofExcept (am.getObjVal? "comparaciones")).getArr?)
    let xs ← arr.mapM fun r => do
      let a ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "a")).getNat?)
      let b ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "b")).getNat?)
      return mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) nat nat (mkNatLit a) (mkNatLit b)
    return listaE pair xs
  if sel.getString=="puertas" then
    let arr ← IO.ofExcept ((← IO.ofExcept (v1.getObjVal? "puertas")).getArr?)
    let xs ← arr.mapM fun r => do
      let row ← IO.ofExcept r.getArr?
      unless row.size==3 do throwError "Aridad de puerta"
      let op ← IO.ofExcept (row[0]!).getStr?
      unless op=="+" || op=="*" do throwError "Operador no permitido v1"
      let a ← IO.ofExcept (row[1]!).getNat?
      let b ← IO.ofExcept (row[2]!).getNat?
      return mkApp3 (Lean.mkConst ``Puerta.mk) (Lean.mkConst (if op=="+" then ``Bool.true else ``Bool.false)) (mkNatLit a) (mkNatLit b)
    return listaE (Lean.mkConst ``Puerta) xs
  if sel.getString=="paresV1" then
    let arr ← IO.ofExcept ((← IO.ofExcept (v1.getObjVal? "igualdades")).getArr?)
    let xs ← arr.mapM fun r => do
      let row ← IO.ofExcept r.getArr?
      unless row.size==2 do throwError "Aridad de comparación"
      let a ← IO.ofExcept (row[0]!).getNat?
      let b ← IO.ofExcept (row[1]!).getNat?
      return mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) nat nat (mkNatLit a) (mkNatLit b)
    return listaE pair xs
  throwError "Selector desconocido"

def filas : List Fila := datosAME% "filas"
def paresAM : List (Nat × Nat) := datosAME% "paresAM"
def puertas : List Puerta := datosAME% "puertas"
def paresV1 : List (Nat × Nat) := datosAME% "paresV1"

def referencia (i : Nat) : Nat := if i<47 then i else if i<59 then i+100 else i-12

def valorP (σ : Nat → Int) (g : Puerta) : Int :=
  if g.suma then σ g.a+σ g.b else σ g.a*σ g.b

def valorV1 (σ : Nat → Int) (i : Nat) : Int :=
  if i<159 then σ i else
    match puertas[i-159]? with
    | some g => valorP σ g
    | none => 0

def cumpleFilas (v : Nat → Int) : List Fila → Prop
  | [] => True
  | r::rs => (if r.suma then v r.a+v r.b=v r.c else v r.a*v r.b=v r.c) ∧ cumpleFilas v rs

def cumplePares (v : Nat → Int) : List (Nat × Nat) → Prop
  | [] => True
  | (a,b)::rs => v a=v b ∧ cumplePares v rs

def sistema (σ : Nat → Int) : Prop :=
  cumpleFilas (fun i=>σ (referencia i)) filas ∧ cumplePares (fun i=>σ (referencia i)) paresAM

def verificador (σ : Nat → Int) : Prop := cumplePares (valorV1 σ) paresV1

theorem equivalencia (σ : Nat → Int) : verificador σ ↔ sistema σ := by
  dsimp [verificador,sistema,cumplePares,cumpleFilas,paresV1,paresAM,filas,valorV1,valorP,puertas,referencia]
  simp [and_assoc]

theorem cuenta : puertas.length=100 ∧
    (puertas.filter (fun g=>g.suma)).length=44 ∧
    (puertas.filter (fun g=> !g.suma)).length=56 ∧ paresV1.length=128 := by exact ⟨rfl,rfl,rfl,rfl⟩

theorem todas_hojas : puertas.all (fun g=>g.a<159 && g.b<159)=true := by rfl

#print axioms equivalencia
#print axioms cuenta
#print axioms todas_hojas
end H100AMV1E
