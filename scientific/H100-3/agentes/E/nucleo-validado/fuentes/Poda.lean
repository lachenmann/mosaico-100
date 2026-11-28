import Conservacion
import Universal
import Lean

namespace H2.Poda
open H100.Circuito
open Lean Elab Term

/-- Las hojas 0..594 conservan el diccionario certificado; los demás índices son constantes y puertas del archivo. -/
private partial def arbol (α : Expr) (v : Array Expr) (a b : Nat) : Expr :=
  if b≤a+1 then mkApp2 (mkConst ``Tabla.hoja) α v[a]!
  else
    let m := (a+b)/2
    mkApp4 (mkConst ``Tabla.rama) α (mkNatLit m) (arbol α v a m) (arbol α v m b)

elab "leerPoda% " path:str part:str : term => do
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile path.getString)
  let nat := Lean.mkConst ``Nat
  if part.getString == "mapa" then
    let xs ← IO.ofExcept j.getArr?
    let v ← IO.ofExcept <| xs.mapM (fun x => return mkNatLit (← x.getNat?))
    unless v.size>0 do throwError "mapa vacío"
    return arbol nat v 0 v.size
  let k ← IO.ofExcept <| (← IO.ofExcept <| j.getObjVal? "k").getNat?
  unless k==593 do throwError "dominio de hojas"
  let c ← IO.ofExcept <| (← IO.ofExcept <| j.getObjVal? "constantes").getArr?
  let g ← IO.ofExcept <| (← IO.ofExcept <| j.getObjVal? "puertas").getArr?
  let p ← IO.ofExcept <| (← IO.ofExcept <| j.getObjVal? "igualdades").getArr?
  unless p.size==423 do throwError "se esperaban 423 pares"
  let n := 595+c.size+g.size
  if part.getString=="tam" then return mkNatLit n
  if part.getString=="salidas" then
    let v ← IO.ofExcept <| p.mapM fun x => do
      let a ← x.getArr?
      unless a.size==2 do throw "par inválido"
      let l ← a[0]!.getNat?
      let r ← a[1]!.getNat?
      unless l<n && r<n do throw "salida fuera del DAG"
      return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) nat nat (mkNatLit l) (mkNatLit r)
    return arbol (mkApp2 (mkConst ``Prod [.zero,.zero]) nat nat) v 0 v.size
  unless part.getString=="nodos" do throwError "selector desconocido"
  let v ← IO.ofExcept <| c.mapM fun x => return mkApp (mkConst ``Nodo.cte) (mkNatLit (← x.getNat?))
  let mut v := v
  for (x,i) in g.zipIdx do
    let a ← IO.ofExcept x.getArr?
    unless a.size==3 do throwError "puerta inválida"
    let op ← IO.ofExcept a[0]!.getStr?
    let o ← match op with
      | "+" => pure ``Nodo.suma | "-" => pure ``Nodo.resta | "*" => pure ``Nodo.prod
      | _ => throwError "operación desconocida"
    let l ← IO.ofExcept a[1]!.getNat?
    let r ← IO.ofExcept a[2]!.getNat?
    unless l<595+c.size+i && r<595+c.size+i do throwError "referencia futura"
    v := v.push (mkApp2 (mkConst o) (mkNatLit l) (mkNatLit r))
  return arbol (mkConst ``Nodo) v 0 v.size

noncomputable def dag (v : Tabla Nodo) (n i : Nat) : Nodo :=
  if i<595 then json i else if i<n then v.leer (i-595) else .cte 0

def valida (nuevo previo : Nat → Nodo) (m : Nat → Nat) (i : Nat) :=
  (nuevo i).orden i && (previo (m i)).orden (m i) &&
  decide (previo (m i)=(nuevo i).trans m)

theorem valores {a b : Nat → Nodo} {m : Nat → Nat} {n : Nat}
    (h : ∀ i<n, valida a b m i = true) (σ : String → Int) (i : Nat) (hi : i<n) :
    valor a σ i=valor b σ (m i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hc := h i hi
    simp only [valida,Bool.and_eq_true,decide_eq_true_eq] at hc
    rw [valor_ec a σ i hc.1.1, valor_ec b σ (m i) hc.1.2, hc.2]
    have ho := hc.1.1
    cases hn : a i <;> simp [Nodo.orden,hn] at ho <;> simp only [Nodo.eval,Nodo.trans]
    all_goals rw [ih _ ho.1 (by omega),ih _ ho.2 (by omega)]

def saltar (i : Nat) := if i<3 then i else i+1

def parOK (ps qs : Tabla (Nat × Nat)) (m : Nat → Nat) (n i : Nat) : Bool :=
  let (u,v) := ps.leer i
  let (a,b) := qs.leer (saltar i)
  decide (u<n ∧ v<n ∧ m u=a ∧ m v=b)

theorem ladosPodados {a b : Nat → Nodo} {ps qs : Tabla (Nat × Nat)} {m : Nat → Nat} {n : Nat}
    (hv : ∀ i<n, valida a b m i = true) (hp : ∀ i<423, parOK ps qs m n i = true)
    (σ : String → Int) (i : Nat) (hi : i<423) :
    valor a σ (ps.leer i).1 = valor b σ (qs.leer (saltar i)).1 ∧
    valor a σ (ps.leer i).2 = valor b σ (qs.leer (saltar i)).2 := by
  have z := hp i hi
  simp only [parOK,decide_eq_true_eq] at z
  exact ⟨(valores hv σ _ z.1).trans (congrArg (valor b σ) z.2.2.1),
      (valores hv σ _ z.2.1).trans (congrArg (valor b σ) z.2.2.2)⟩

def cumple (g : Nat → Nodo) (ps : Tabla (Nat × Nat)) (σ : String → Int) :=
  ∀ i<423, valor g σ (ps.leer i).1=valor g σ (ps.leer i).2

def admite423 (g : Nat → Nodo) (ps : Tabla (Nat × Nat)) (e p : Int) :=
  ∃ w : Fin 593 → Int, (∀ i, 0<w i) ∧ cumple g ps (fun x => vector e p w (indice.buscar x))

theorem sinParticion (σ : String → Int) :
    (∀ i<423, Conservacion.fila σ (saltar i)) ↔ satisface json salidasJSON σ := by
  constructor
  · intro data
    have restantes (i : Nat) (hi : i<424) (hn : i≠3) : Conservacion.fila σ i := by
      by_cases a : i<3
      · simpa [saltar,a] using data i (by omega)
      · have b : ¬i-1<3 := by omega
        simpa [saltar,b,show i-1+1=i by omega] using data (i-1) (by omega)
    intro i hi
    by_cases hm : i=3
    · subst i
      exact Conservacion.infiereParticion σ (fun j hj hn => restantes j (by omega) hn)
    · exact restantes i hi hm
  · intro h i hi
    exact h (saltar i) (by unfold saltar; split <;> omega)

theorem universal (g : Nat → Nodo) (ps : Tabla (Nat × Nat))
    (ext : ∀ σ i, i<423 →
        valor g σ (ps.leer i).1 = valor json σ (salidasJSON.leer (saltar i)).1 ∧
        valor g σ (ps.leer i).2 = valor json σ (salidasJSON.leer (saltar i)).2)
    (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ admite423 g ps e p := by
  apply (H12.Universal.teoremaUNI01 e p he hp).trans
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,fun i hi => ?_⟩
    obtain ⟨x,y⟩ := ext (fun t => vector e p w (indice.buscar t)) i hi
    exact x.trans (((sinParticion _).mpr h i hi).trans y.symm)
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,(sinParticion _).mp (fun i hi => ?_)⟩
    obtain ⟨x,y⟩ := ext (fun t => vector e p w (indice.buscar t)) i hi
    exact x.symm.trans ((h i hi).trans y)

#print axioms universal
end H2.Poda
