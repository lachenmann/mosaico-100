import Circuito
import Lean

namespace H2.Literal
open H100.Circuito Lean Elab Term

private partial def arbol (α : Expr) (xs : Array Expr) (a b : Nat) : Expr :=
  if b≤a+1 then mkApp2 (mkConst ``Tabla.hoja) α xs[a]!
  else let m := (a+b)/2
       mkApp4 (mkConst ``Tabla.rama) α (mkNatLit m) (arbol α xs a m) (arbol α xs m b)

private def leer (p : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile p))
private def lista (j : Json) (k : String) : IO (Array Json) := do
  IO.ofExcept <| (← IO.ofExcept (j.getObjVal? k)).getArr?

elab "mosaico% " arch:str sel:str : term => do
  let nom := arch.getString
  let s := sel.getString
  let dag ← leer ("H100-2/circuitos/"++nom++".json")
  let dic ← leer ("H100-2/circuitos/"++nom++"-testigos.json")
  let cert ← leer ("H100-2/experimentos/"++nom++"-cotejo.json")
  let vars ← IO.ofExcept dic.getArr?
  let c ← lista dag "constantes"
  let off := 2+vars.size+c.size
  let k ← IO.ofExcept (← IO.ofExcept (dag.getObjVal? "k")).getNat?
  unless k==vars.size do throwError "diccionario de testigos"
  let nat := Lean.mkConst ``Nat
  let data := if ["raw","pr","nr"].contains s then cert else dag
  let gs ← lista data "puertas"
  let ps ← lista data "igualdades"
  let limite := off+gs.size
  if ["nr","nf"].contains s then return mkNatLit limite
  if s=="cantidad" then return mkNatLit ps.size
  if ["mp","rg"].contains s then
    let a ← lista cert (if s=="mp" then "mapa" else "reglas")
    unless a.size==off+(← lista cert "puertas").size do throwError "longitud del cotejo"
    let v ← IO.ofExcept <| a.mapM fun z => return mkNatLit (← z.getNat?)
    return arbol nat v 0 v.size
  if ["pf","pr"].contains s then
    let v ← IO.ofExcept <| ps.mapM fun z => do
      let a ← z.getArr?
      unless a.size==2 do throw "salida"
      let x ← a[0]!.getNat?
      let y ← a[1]!.getNat?
      unless x<limite && y<limite do throw "extremo ausente"
      return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat nat (mkNatLit x) (mkNatLit y)
    return arbol (mkApp2 (mkConst ``Prod [.zero,.zero]) nat nat) v 0 v.size
  unless ["fis","raw"].contains s do throwError "selector"
  let mut v := #[]
  for x in #[Json.str "e",Json.str "p"]++vars do
    v := v.push (mkApp (mkConst ``Nodo.var) (mkStrLit (← IO.ofExcept x.getStr?)))
  for x in c do
    v := v.push (mkApp (mkConst ``Nodo.cte) (mkNatLit (← IO.ofExcept x.getNat?)))
  for g in gs do
    let a ← IO.ofExcept g.getArr?
    unless a.size==3 do throwError "aridad"
    let op ← IO.ofExcept a[0]!.getStr?
    let o ← match op with
      | "+" => pure ``Nodo.suma | "-" => pure ``Nodo.resta | "*" => pure ``Nodo.prod
      | _ => throwError "primitiva inválida"
    let x ← IO.ofExcept a[1]!.getNat?
    let y ← IO.ofExcept a[2]!.getNat?
    unless x<v.size && y<v.size do throwError "referencia futura"
    v := v.push (mkApp2 (mkConst o) (mkNatLit x) (mkNatLit y))
  return arbol (mkConst ``Nodo) v 0 v.size

def grafo (t : Tabla Nodo) (n i : Nat) : Nodo := if i<n then t.leer i else .cte 0
def regla : Nat → Regla
  | 0 => .directa | 1 => .conmuta | 2 => .ceroIzq | 3 => .ceroDer | _ => .unoIzq
def chequea (a b : Tabla (Nat × Nat)) (t : Nat → Testigo) (n i : Nat) :=
  let (u,v) := a.leer i
  let (x,y) := b.leer i
  decide (u<n ∧ v<n ∧ (t u).1=x ∧ (t v).1=y)

theorem cadaPar {a b : Nat → Nodo} {p q : Tabla (Nat × Nat)} {t : Nat → Testigo} {n h l : Nat}
    (hn : ∀ i<n, localOK a b t h i=true) (ho : ∀ i,(b i).orden i=true)
    (hc : ∀ i<l, chequea p q t n i=true) (σ : String → Int) (i : Nat) (hi : i<l) :
    valor a σ (p.leer i).1 = valor b σ (q.leer i).1 ∧
    valor a σ (p.leer i).2 = valor b σ (q.leer i).2 := by
  have z := hc i hi
  simp only [chequea,decide_eq_true_eq] at z
  exact ⟨(simulacion hn ho σ _ z.1).trans (congrArg (valor b σ) z.2.2.1),
         (simulacion hn ho σ _ z.2.1).trans (congrArg (valor b σ) z.2.2.2)⟩
end H2.Literal
