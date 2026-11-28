import AMCertificado
import Lean

namespace H100AM
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 65536

structure FilaA where
  suma : Bool
  a : Nat
  b : Nat
  c : Nat

def cumpleA (v : Nat → Int) (r : FilaA) : Prop :=
  if r.suma then v r.a+v r.b=v r.c else v r.a*v r.b=v r.c

def cumpleListaA (v : Nat → Int) : List FilaA → Prop
  | [] => True
  | r::rs => cumpleA v r ∧ cumpleListaA v rs

def cumpleListaC (v : Nat → Int) : List (Nat × Nat) → Prop
  | [] => True
  | (a,b)::rs => v a=v b ∧ cumpleListaC v rs

private def lista (α : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) α x acc)
    (mkApp (Lean.mkConst ``List.nil [.zero]) α)

elab "amLiteral% " selector:str : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "H100-3/agentes/B/MOSAICO-100-AM.json"))
  let a ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "ecuaciones_aritmeticas")).getArr?)
  let c ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "comparaciones")).getArr?)
  unless a.size==100 && c.size==28 do throwError "Dimensiones de AM"
  let n := Lean.mkConst ``Nat
  if selector.getString=="constantes" then
    let cs ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "constantes")).getArr?)
    unless cs.size==12 do throwError "Constantes de AM"
    return lista n (← cs.mapM fun x => return mkNatLit (← IO.ofExcept x.getNat?))
  if selector.getString=="aritmeticas" then
    let xs ← a.mapM fun r => do
      let op ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "operacion")).getStr?)
      unless op=="+" || op=="*" do throwError "Operación de AM"
      let x ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "a")).getNat?)
      let y ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "b")).getNat?)
      let z ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "c")).getNat?)
      unless x<159 && y<159 && z<159 do throwError "Referencia inexistente"
      return mkApp4 (Lean.mkConst ``FilaA.mk) (Lean.mkConst (if op=="+" then ``Bool.true else ``Bool.false))
        (mkNatLit x) (mkNatLit y) (mkNatLit z)
    return lista (Lean.mkConst ``FilaA) xs
  if selector.getString=="comparaciones" then
    let xs ← c.mapM fun r => do
      let x ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "a")).getNat?)
      let y ← IO.ofExcept ((← IO.ofExcept (r.getObjVal? "b")).getNat?)
      return mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) n n (mkNatLit x) (mkNatLit y)
    return lista (mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) n n) xs
  throwError "Selector de AM"

def filasA : List FilaA := amLiteral% "aritmeticas"
def filasC : List (Nat × Nat) := amLiteral% "comparaciones"
def constantesAM : List Nat := amLiteral% "constantes"

noncomputable def constanteDag (i : Nat) : Nat :=
  match H23.Fisico100.dag i with
  | .cte n => n
  | _ => 0

theorem mismas_constantes : constantesAM =
    [constanteDag 47,constanteDag 48,constanteDag 49,constanteDag 50,
     constanteDag 51,constanteDag 52,constanteDag 53,constanteDag 54,
     constanteDag 55,constanteDag 56,constanteDag 57,constanteDag 58] := by rfl

def literal (e p : Nat) (w : Fin 145 → H21.Enunciado.Positivo) : Prop :=
  cumpleListaA (valorAM e p w) filasA ∧ cumpleListaC (valorAM e p w) filasC

theorem literal_coincide (e p : Nat) (w : Fin 145 → H21.Enunciado.Positivo) :
    literal e p w ↔ AM e p w := by rfl

theorem cuenta_sumas : (filasA.filter (fun r=>r.suma)).length=44 := by rfl
theorem cuenta_productos : (filasA.filter (fun r=> !r.suma)).length=56 := by rfl
theorem cuenta_aritmeticas : filasA.length=100 := by rfl
theorem cuenta_comparaciones : filasC.length=28 := by rfl
theorem coste_100 : (filasA.filter (fun r=>r.suma)).length+
    (filasA.filter (fun r=> !r.suma)).length=100 := by rfl
theorem ecuaciones_128 : filasA.length+filasC.length=128 := by rfl

theorem emision_literal (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ ∃ w : Fin 145 → H21.Enunciado.Positivo, literal e p w := by
  simpa only [literal_coincide] using misma_emision e p he hp

theorem certificadoAM :
    (∀ e p : Nat, 0<e → 0<p → (H11.Fuente.Emite e p ↔
      ∃ w : Fin 145 → H21.Enunciado.Positivo, literal e p w)) ∧
    (filasA.filter (fun r=>r.suma)).length=44 ∧
    (filasA.filter (fun r=> !r.suma)).length=56 ∧
    filasA.length+filasC.length=128 :=
  ⟨emision_literal,cuenta_sumas,cuenta_productos,ecuaciones_128⟩

#print axioms literal_coincide
#print axioms emision_literal
#print axioms cuenta_sumas
#print axioms cuenta_productos
#print axioms mismas_constantes
#print axioms certificadoAM
end H100AM
