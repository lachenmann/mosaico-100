import Lean

namespace H100.Circuito

inductive Nodo where
  | var (nombre : String)
  | cte (n : Nat)
  | suma (a b : Nat)
  | resta (a b : Nat)
  | prod (a b : Nat)
  deriving DecidableEq

def Nodo.eval (σ : String → Int) (v : Nat → Int) : Nodo → Int
  | .var x => σ x
  | .cte n => n
  | .suma a b => v a + v b
  | .resta a b => v a - v b
  | .prod a b => v a * v b

def Nodo.trans (μ : Nat → Nat) : Nodo → Nodo
  | .var x => .var x
  | .cte n => .cte n
  | .suma a b => .suma (μ a) (μ b)
  | .resta a b => .resta (μ a) (μ b)
  | .prod a b => .prod (μ a) (μ b)

def Nodo.orden (i : Nat) : Nodo → Bool
  | .var _ | .cte _ => true
  | .suma a b | .resta a b | .prod a b => decide (a < i ∧ b < i)

def valor (g : Nat → Nodo) (σ : String → Int) (i : Nat) : Int :=
  (g i).eval σ (fun a => if _h : a < i then valor g σ a else 0)
termination_by i

theorem valor_ec (g : Nat → Nodo) (σ : String → Int) (i : Nat)
    (h : (g i).orden i = true) : valor g σ i = (g i).eval σ (valor g σ) := by
  rw [valor]
  cases hgi : g i <;> simp [hgi, Nodo.orden] at h <;> simp_all [Nodo.eval]

inductive Regla where
  | directa | conmuta | ceroIzq | ceroDer | unoIzq

def autoriza (g : Nat → Nodo) (j : Nat) (n : Nodo) : Regla → Bool
  | .directa => decide (g j = n)
  | .conmuta =>
    match n with
    | .suma a b => decide (g j = .suma b a)
    | .prod a b => decide (g j = .prod b a)
    | _ => false
  | .ceroIzq =>
    match n with
    | .suma a b => decide (g a = .cte 0 ∧ j = b)
    | .prod a _ => decide (g a = .cte 0 ∧ j = a)
    | _ => false
  | .ceroDer =>
    match n with
    | .suma a b | .resta a b => decide (g b = .cte 0 ∧ j = a)
    | .prod _ b => decide (g b = .cte 0 ∧ j = b)
    | _ => false
  | .unoIzq =>
    match n with
    | .prod a b => decide (g a = .cte 1 ∧ j = b)
    | _ => false

theorem paso {g : Nat → Nodo} {σ : String → Int} {v : Nat → Int}
    (hv : ∀ j, v j = (g j).eval σ v) (j : Nat) (n : Nodo) (r : Regla)
    (h : autoriza g j n r = true) : v j = n.eval σ v := by
  have hcte (a k : Nat) (hc : g a = .cte k) : v a = (k : Int) := by
    rw [hv a, hc, Nodo.eval]
  cases r <;> cases n <;> simp [autoriza] at h
  all_goals first
    | rw [hv j, h] <;> simp [Nodo.eval, Int.add_comm, Int.mul_comm]
    | rcases h with ⟨hc, rfl⟩
      first | simp [Nodo.eval, hcte _ _ hc]

abbrev Testigo := Nat × Regla

def localOK (s g : Nat → Nodo) (t : Nat → Testigo) (lim : Nat) (i : Nat) : Bool :=
  (s i).orden i && decide ((t i).1 < lim) &&
    autoriza g (t i).1 ((s i).trans (fun a => (t a).1)) (t i).2

theorem simulacion {s g : Nat → Nodo} {t : Nat → Testigo} {ns ng : Nat}
    (hs : ∀ i < ns, localOK s g t ng i = true)
    (hg : ∀ i, (g i).orden i = true) (σ : String → Int) (i : Nat) (hi : i < ns) :
    valor s σ i = valor g σ (t i).1 := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hc := hs i hi
    simp only [localOK, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ho := hc.1.1
    have hp := paso (fun j => valor_ec g σ j (hg j)) _ _ _ hc.2
    rw [valor_ec s σ i ho, hp]
    cases hn : s i <;> simp [hn, Nodo.orden] at ho <;> simp only [Nodo.trans, Nodo.eval]
    all_goals rw [ih _ ho.1 (by omega), ih _ ho.2 (by omega)]

/- Un árbol de potencias de dos permite reducir la comprobación finita con
   profundidad logarítmica. El teorema da acceso a cada índice del intervalo. -/
def todos (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | k+1, a => todos p k a && todos p k (a+2^k)

theorem todos_correcto {p : Nat → Bool} (k a i : Nat)
    (h : todos p k a = true) (lo : a ≤ i) (hi : i < a + 2^k) : p i = true := by
  induction k generalizing a with
  | zero => have : a = i := by simpa using (show a = i by simp at hi; omega)
            simpa [todos, this] using h
  | succ k ih =>
    simp only [todos, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at hi
    by_cases he : i < a + 2^k
    · exact ih a h.1 lo he
    · exact ih (a+2^k) h.2 (by omega) (by omega)

inductive Tabla (α : Type) where
  | hoja (v : α)
  | rama (corte : Nat) (izq der : Tabla α)

def Tabla.leer {α : Type} : Tabla α → Nat → α
  | .hoja v, _ => v
  | .rama c l r, i => if i < c then l.leer i else r.leer i

end H100.Circuito

namespace H100.Circuito
open Lean Elab Term

/- El elaborador lee las dos serializaciones originales. Python se usa aquí
   exclusivamente para descomprimir gzip, con salida binaria sin recodificar.
   El núcleo recibe árboles literales de constructores, sin oráculos de prueba. -/
private def abrirJSON (ruta : String) (comprimido : Bool) : IO Json := do
  let texto ← if comprimido then do
    let p ← IO.Process.output { cmd := "python", args := #["-I", "-B", "-c",
      "import gzip,sys;sys.stdout.buffer.write(gzip.open(sys.argv[1],'rb').read())", ruta] }
    if p.exitCode != 0 then throw (IO.userError p.stderr)
    pure p.stdout
  else IO.FS.readFile ruta
  IO.ofExcept (Json.parse texto)

private def nodoBin (fila : Json) : Except String Expr := do
  let a ← fila.getArr?
  unless a.size == 3 do throw "puerta sin tres campos"
  let operador ← a[0]!.getStr?
  let c ← match operador with
    | "+" => pure ``Nodo.suma | "-" => pure ``Nodo.resta | "*" => pure ``Nodo.prod
    | s => throw ("operador desconocido " ++ s)
  return mkApp2 (mkConst c) (mkNatLit (← a[1]!.getNat?)) (mkNatLit (← a[2]!.getNat?))

private def hojaCruda (j : Json) : Except String Expr := do
  if let .str s := j then return mkApp (mkConst ``Nodo.var) (mkStrLit s)
  return mkApp (mkConst ``Nodo.cte) (mkNatLit (← j.getNat?))

private def parN (u v : Expr) := mkApp4 (mkConst ``Prod.mk [.zero,.zero])
  (mkConst ``Nat) (mkConst ``Nat) u v

private def tipoPar (α β : Name) :=
  mkApp2 (mkConst ``Prod [.zero,.zero]) (mkConst α) (mkConst β)

private def importar (sel : String) : IO (Expr × Array Expr) := do
  if sel == "real" || sel == "salidas" then
    let dag ← abrirJSON "circuitos/universal.json.gz" true
    let nombres ← abrirJSON "circuitos/testigos-universal.json.gz" true
    IO.ofExcept <| do
      let vars ← nombres.getArr?
      let k ← (← dag.getObjVal? "k").getNat?
      let ctes ← (← dag.getObjVal? "constantes").getArr?
      let puertas ← (← dag.getObjVal? "puertas").getArr?
      let pares ← (← dag.getObjVal? "igualdades").getArr?
      unless k == vars.size && k == 593 && ctes.size == 4 &&
        puertas.size == 2846 && pares.size == 424 do throw "dimensiones del JSON"
      if sel == "real" then
        let hojas := #[Json.str "e", Json.str "p"] ++ vars ++ ctes
        return (mkConst ``Nodo, (← hojas.mapM hojaCruda) ++ (← puertas.mapM nodoBin))
      let xs ← pares.mapM fun fila => do
        let a ← fila.getArr?
        unless a.size == 2 do throw "salida sin dos referencias"
        return parN (mkNatLit (← a[0]!.getNat?)) (mkNatLit (← a[1]!.getNat?))
      return (tipoPar ``Nat ``Nat, xs)
  else
    let crudo ← abrirJSON "H100-1.1/experimentos/circuito_testigo.json" false
    IO.ofExcept <| do
      let nodos ← (← crudo.getObjVal? "nodos").getArr?
      let salidas ← (← crudo.getObjVal? "ecuaciones").getArr?
      let t ← (← crudo.getObjVal? "testigo").getArr?
      unless nodos.size == 4220 && t.size == 4220 && salidas.size == 424 do
        throw "dimensiones de la especificación"
      if sel == "crudo" then
        let xs ← nodos.mapM fun j => do
          let a ← j.getArr?
          if (← a[0]!.getStr?) == "leaf" then
            unless a.size == 2 do throw "hoja cruda con campos sobrantes"
            hojaCruda a[1]!
          else nodoBin j
        return (mkConst ``Nodo, xs)
      if sel == "obligaciones" then
        let xs ← salidas.mapM fun j => do
          let a ← j.getArr?
          unless a.size == 3 do throw "obligación sin nombre y dos referencias"
          let _ ← a[0]!.getStr?
          return parN (mkNatLit (← a[1]!.getNat?)) (mkNatLit (← a[2]!.getNat?))
        return (tipoPar ``Nat ``Nat, xs)
      unless sel == "mapa" do throw "tabla desconocida"
      let xs ← t.mapM fun j => do
        let a ← j.getArr?
        unless a.size == 2 do throw "entrada del testigo"
        let r ← match ← a[1]!.getStr? with
          | "directa" => pure ``Regla.directa | "conmuta" => pure ``Regla.conmuta
          | "ceroIzq" => pure ``Regla.ceroIzq | "ceroDer" => pure ``Regla.ceroDer
          | "unoIzq" => pure ``Regla.unoIzq | s => throw ("regla desconocida " ++ s)
        return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Regla)
          (mkNatLit (← a[0]!.getNat?)) (mkConst r)
      return (tipoPar ``Nat ``Regla, xs)

private partial def arbol (α : Expr) (datos : Array Expr) (lo hi : Nat) : Expr :=
  if hi ≤ lo+1 then mkApp2 (mkConst ``Tabla.hoja) α datos[lo]!
  else
    let c := (lo+hi)/2
    mkApp4 (mkConst ``Tabla.rama) α (mkNatLit c)
      (arbol α datos lo c) (arbol α datos c hi)

elab "tablaH100% " s:str : term => do
  let (α, datos) ← importar s.getString
  return arbol α datos 0 datos.size

set_option maxRecDepth 16384
set_option maxHeartbeats 0

noncomputable def nodosJSON : Tabla Nodo := tablaH100% "real"
noncomputable def nodosCrudos : Tabla Nodo := tablaH100% "crudo"
noncomputable def testigo : Tabla Testigo := tablaH100% "mapa"
noncomputable def salidasJSON : Tabla (Nat × Nat) := tablaH100% "salidas"
noncomputable def obligaciones : Tabla (Nat × Nat) := tablaH100% "obligaciones"

/- Índice inverso del diccionario; la verificación de abajo certifica cada
   posición, incluidos e y p. Una valoración por nombres cubre así todo vector. -/
inductive Indice where
  | hoja (i : Nat)
  | rama (clave : String) (izq der : Indice)

def Indice.buscar : Indice → String → Nat
  | .hoja i, _ => i
  | .rama c l r, s => if s < c then l.buscar s else r.buscar s

private partial def arbolNombres (v : Array (String × Nat)) (a b : Nat) : Expr :=
  if b ≤ a+1 then mkApp (mkConst ``Indice.hoja) (mkNatLit v[a]!.2)
  else
    let c := (a+b)/2
    mkApp3 (mkConst ``Indice.rama) (mkStrLit v[c]!.1)
      (arbolNombres v a c) (arbolNombres v c b)

elab "diccionarioH100%" : term => do
  let j ← abrirJSON "circuitos/testigos-universal.json.gz" true
  let xs ← IO.ofExcept <| do (← j.getArr?).mapM Json.getStr?
  let ns := #["e","p"] ++ xs
  let ordenadas := (ns.zipIdx).qsort (fun a b => a.1 < b.1)
  return arbolNombres ordenadas 0 ordenadas.size

noncomputable def indice : Indice := diccionarioH100%

noncomputable def json (i : Nat) : Nodo := if i < 3445 then nodosJSON.leer i else .cte 0
noncomputable def crudo (i : Nat) : Nodo := nodosCrudos.leer i
noncomputable def destino (i : Nat) : Nat := (testigo.leer i).1

noncomputable def ordenJSON (i : Nat) := (json i).orden i
noncomputable def cotejaNodo (i : Nat) := if i < 4220 then localOK crudo json testigo.leer 3445 i else true
noncomputable def cotejaPar (i : Nat) :=
  let (a,b) := obligaciones.leer i
  let (u,v) := salidasJSON.leer i
  decide (a < 4220 ∧ b < 4220 ∧ u < 3445 ∧ v < 3445 ∧ destino a = u ∧ destino b = v)

noncomputable def cotejaNombre (i : Nat) :=
  match json i with
  | .var x => decide (indice.buscar x = i)
  | _ => false

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem tabla_orden : todos ordenJSON 12 0 = true := by rfl
theorem tabla_local : todos cotejaNodo 13 0 = true := by rfl
theorem tabla_pares : todos (fun i => if i < 424 then cotejaPar i else true) 9 0 = true := by rfl
theorem tabla_nombres : todos (fun i => if i < 595 then cotejaNombre i else true) 10 0 = true := by rfl

theorem json_ordenado (i : Nat) : (json i).orden i = true := by
  by_cases hi : i < 3445
  · exact todos_correcto 12 0 i tabla_orden (by omega) (by omega)
  · simp [json, hi, Nodo.orden]

theorem entrada_arbitraria (asignacion : Nat → Int) (i : Nat) (hi : i < 595) :
    valor json (fun x => asignacion (indice.buscar x)) i = asignacion i := by
  have h := todos_correcto 10 0 i tabla_nombres (by omega) (by omega)
  simp only [hi, ite_true, cotejaNombre] at h
  rw [valor_ec _ _ _ (json_ordenado i)]
  cases he : json i <;> simp [he] at h
  simp [Nodo.eval, h]

theorem parametros_constantes :
    json 0 = .var "e" ∧ json 1 = .var "p" ∧ json 595 = .cte 0 ∧
    json 596 = .cte 1 ∧ json 597 = .cte 2 ∧ json 598 = .cte 315 := by decide

theorem eval_crudo_eq_json (σ : String → Int) (i : Nat) (hi : i < 4220) :
    valor crudo σ i = valor json σ (destino i) := by
  apply simulacion (s := crudo) (g := json) (t := testigo.leer) (ng := 3445) (ns := 4220)
  · intro j hj
    have h := todos_correcto 13 0 j tabla_local (by omega) (by omega)
    simpa [cotejaNodo, hj] using h
  · exact json_ordenado
  · exact hi

theorem extremos (σ : String → Int) (i : Nat) (hi : i < 424) :
    let (a,b) := obligaciones.leer i
    let (u,v) := salidasJSON.leer i
    valor crudo σ a = valor json σ u ∧ valor crudo σ b = valor json σ v := by
  have hh := todos_correcto 9 0 i tabla_pares (by omega) (by omega)
  simp only [hi, ite_true, cotejaPar, decide_eq_true_eq] at hh
  dsimp only
  exact ⟨hh.2.2.2.2.1 ▸ eval_crudo_eq_json σ _ hh.1,
         hh.2.2.2.2.2 ▸ eval_crudo_eq_json σ _ hh.2.1⟩

def satisface (g : Nat → Nodo) (pares : Tabla (Nat × Nat)) (σ : String → Int) :=
  ∀ i < 424, valor g σ (pares.leer i).1 = valor g σ (pares.leer i).2

theorem sistema_iff (σ : String → Int) :
    satisface crudo obligaciones σ ↔ satisface json salidasJSON σ := by
  constructor <;> intro h i hi <;> have hab := extremos σ i hi
  · exact hab.1 ▸ hab.2 ▸ h i hi
  · exact hab.1.symm ▸ hab.2.symm ▸ h i hi

def vector (e p : Int) (w : Fin 593 → Int) (i : Nat) : Int :=
  if i = 0 then e else if i = 1 then p else if h : i-2 < 593 then w ⟨i-2, h⟩ else 0

theorem posiciones (e p : Int) (w : Fin 593 → Int) (k : Fin 593) :
    vector e p w 0 = e ∧ vector e p w 1 = p ∧ vector e p w (k.val+2) = w k := by
  simp [vector]

def admite (g : Nat → Nodo) (pares : Tabla (Nat × Nat)) (e p : Int) : Prop :=
  ∃ w : Fin 593 → Int, (∀ k, 0 < w k) ∧
    satisface g pares (fun nombre => vector e p w (indice.buscar nombre))

theorem existencial_iff (e p : Int) :
    admite crudo obligaciones e p ↔ admite json salidasJSON e p := by
  constructor <;> rintro ⟨w, hw, h⟩
  · exact ⟨w, hw, (sistema_iff _).mp h⟩
  · exact ⟨w, hw, (sistema_iff _).mpr h⟩

def Contaje := Nat × Nat × Nat

def cuenta (n : Nodo) : Contaje :=
  match n with
  | .suma .. => (1,0,0) | .resta .. => (0,1,0) | .prod .. => (0,0,1)
  | _ => (0,0,0)

def recuento (g : Nat → Nodo) : Nat → Nat → Contaje
  | 0, a => cuenta (g a)
  | k+1, a =>
    let (x,y,z) := recuento g k a
    let (u,v,w) := recuento g k (a+2^k)
    (x+u,y+v,z+w)

theorem coste_json : recuento json 12 0 = (1341,559,946) := by rfl

#print axioms tabla_local
#print axioms extremos
#print axioms sistema_iff
#print axioms entrada_arbitraria
#print axioms existencial_iff
#print axioms coste_json

/- Controles negativos sobre un campo de cada clase. -/
example : localOK crudo (fun i => if i = 2 then .var "N" else json i) testigo.leer 3445 3 = false := by rfl
example : localOK crudo (fun i => if i = 599 then .suma 2 597 else json i) testigo.leer 3445 7 = false := by rfl
example : destino (obligaciones.leer 0).1 ≠ (salidasJSON.leer 0).2 := by decide

end H100.Circuito
