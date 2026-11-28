import H2Compara
import Universal

namespace H2.Cert
open Lean Elab Term H100.Circuito

private def leerJSON (path : String) : IO Json := do
  let txt ← if path.endsWith ".gz" then do
    let p ← IO.Process.output {cmd := "python", args := #["-I","-B","-c",
      "import gzip,sys;sys.stdout.buffer.write(gzip.open(sys.argv[1],'rb').read())",path]}
    if p.exitCode != 0 then throw (IO.userError p.stderr)
    pure p.stdout
  else IO.FS.readFile path
  IO.ofExcept (Json.parse txt)

private def natural (j : Json) : Except String Expr := return mkNatLit (← j.getNat?)

private def puerta (j : Json) : Except String Expr := do
  let a ← j.getArr?
  unless a.size == 3 do throw "puerta incorrecta"
  let op ← match ← a[0]!.getStr? with
    | "+" => pure ``Nodo.suma
    | "-" => pure ``Nodo.resta
    | "*" => pure ``Nodo.prod
    | _ => throw "operación incorrecta"
  return mkApp2 (mkConst op) (←natural a[1]!) (←natural a[2]!)

private def par (j : Json) : Except String Expr := do
  let a ← j.getArr?
  unless a.size == 2 do throw "se requiere un par"
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    (← natural a[0]!) (← natural a[1]!)

private partial def patron (j : Json) : Except String Expr := do
  if j == .null then return mkConst ``Patron.hoja
  if let .arr a := j then
    unless a.size == 2 do throw "patrón binario incorrecto"
    return mkApp2 (mkConst ``Patron.bin) (←patron a[0]!) (←patron a[1]!)
  return mkApp (mkConst ``Patron.usa) (←natural j)

private def fila (j : Json) : Except String Expr := do
  let a ← j.getArr?
  unless a.size == 4 do throw "fila de certificación incorrecta"
  return mkApp4 (mkConst ``Fila.mk) (←natural a[0]!) (←natural a[1]!)
    (←patron a[2]!) (←patron a[3]!)

private partial def arbol (ty : Expr) (arr : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then mkApp2 (mkConst ``Tabla.hoja) ty arr[lo]!
  else let c := (lo+hi)/2
       mkApp4 (mkConst ``Tabla.rama) ty (mkNatLit c) (arbol ty arr lo c) (arbol ty arr c hi)

elab "h2tabla% " path:str modo:str : term => do
  let j ← leerJSON path.getString
  let nombres ← leerJSON "circuitos/testigos-universal.json.gz"
  let v ← IO.ofExcept <| do
    let ps := mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat)
    let objeto := modo.getString
    if objeto == "filas" || objeto == "extremos" then
      let xs ← (←j.getObjVal? objeto).getArr?
      unless xs.size > 0 do throw "certificado vacío"
      if objeto == "extremos" then
        unless xs.size == 424 do throw "cantidad de extremos"
        return arbol ps (←xs.mapM par) 0 xs.size
      return arbol (mkConst ``Fila) (←xs.mapM fila) 0 xs.size
    let k ← (←j.getObjVal? "k").getNat?
    let vars ← nombres.getArr?
    let gs ← (←j.getObjVal? "puertas").getArr?
    let cs ← (←j.getObjVal? "constantes").getArr?
    let es ← (←j.getObjVal? "igualdades").getArr?
    unless k == 593 && vars.size == k && es.size == 424 do throw "dimensiones incorrectas"
    if objeto == "pares" then return arbol ps (←es.mapM par) 0 es.size
    unless objeto == "nodos" do throw "selector desconocido"
    let vs ← (#[Json.str "e",Json.str "p"] ++ vars).mapM (fun v => do
      return mkApp (mkConst ``Nodo.var) (mkStrLit (←v.getStr?)))
    let ctes ← cs.mapM (fun v => do return mkApp (mkConst ``Nodo.cte) (←natural v))
    let arr := vs ++ ctes ++ (←gs.mapM puerta)
    return arbol (mkConst ``Nodo) arr 0 arr.size
  return v

elab "h2largo% " path:str campo:str : term => do
  let j ← leerJSON path.getString
  let n ← IO.ofExcept <| do
    let xs ← (←j.getObjVal? campo.getString).getArr?
    return xs.size
  return mkNatLit n

noncomputable def origenN : Tabla Nodo := h2tabla% "circuitos/universal.json.gz" "nodos"
noncomputable def origenP : Tabla (Nat × Nat) := h2tabla% "circuitos/universal.json.gz" "pares"
set_option maxRecDepth 16384
theorem origen_nodos : origenN = nodosJSON := rfl
theorem origen_pares : origenP = salidasJSON := rfl

noncomputable def indiceOK (f : Nat → Fila) (sal : Tabla (Nat × Nat)) (mapa : Nat → Nat × Nat)
    (lim n i : Nat) : Bool :=
  let (a,b) := salidasJSON.leer i
  let (u,v) := sal.leer i
  let (p,q) := mapa i
  decide (p < n ∧ q < n ∧ (f p).iz = a ∧ (f p).de = u ∧
    (f q).iz = b ∧ (f q).de = v ∧ u < lim ∧ v < lim)

theorem extremosDe {g : Nat → Nodo} (hg : ∀ i, (g i).orden i = true)
    (f : Nat → Fila) (sal : Tabla (Nat × Nat)) (mapa : Nat → Nat × Nat) (lim n : Nat)
    (ht : ∀ k < n, verifica json g f k = true)
    (hs : ∀ i < 424, indiceOK f sal mapa lim n i = true) (σ : String → Int)
    (i : Nat) (hi : i < 424) :
    valor json σ (salidasJSON.leer i).1 = valor g σ (sal.leer i).1 ∧
    valor json σ (salidasJSON.leer i).2 = valor g σ (sal.leer i).2 := by
  have h := hs i hi
  simp only [indiceOK, decide_eq_true_eq] at h
  exact ⟨h.2.2.1 ▸ h.2.2.2.1 ▸ verifica_ok json_ordenado hg f n ht σ _ h.1,
         h.2.2.2.2.1 ▸ h.2.2.2.2.2.1 ▸ verifica_ok json_ordenado hg f n ht σ _ h.2.1⟩

end H2.Cert
