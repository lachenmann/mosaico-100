-- ControlE posterior; adapta explícitamente ControlMinimo de A y Control24 histórico.
import Certificado100
import Lean
open Lean Elab Command

#print axioms H23.Fisico100.orden
#print axioms H23.Fisico100.coste
#print axioms H23.Fisico100.modeloFisico
#print axioms H23.Semilla.completoGlobal
#print axioms H23.Mosaico.aModelo
#print axioms H23.Mosaico.deModelo
#print axioms H23.Semilla.sonidoSemilla
#print axioms H23.Terminal.emision
#print axioms H23.Terminal.certificado

namespace H103.AuditoriaE
example (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ ∃ w : Fin 45 → {n : Nat // 0<n},
      ∀ i : Fin 28, let v := H100.Circuito.valor H23.Fisico100.dag
                              (H23.Fisico100.asigna e p (fun j => ((w j).val : Int)))
                    let par := H23.Fisico100.pares.leer i.val
                    v par.1 = v par.2 :=
  H23.Terminal.certificado.1 e p he hp

/- Recorrido del entorno nuevo. Se adapta el control histórico Control24;
   ninguna fila del inventario anterior se usa como término de prueba. -/
private def clase : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ => "inductive"
  | .quotInfo _ => "quotient"
private def hijos (ci : ConstantInfo) : NameSet := Id.run do
  let mut s := ci.getUsedConstantsAsSet
  match ci with
  | .recInfo r =>
    for regla in r.rules do
      s := s.insert regla.ctor ++ regla.rhs.getUsedConstantsAsSet
  | .inductInfo v => for i in v.all do s := s.insert i
  | .ctorInfo v => s := s.insert v.induct
  | _ => pure ()
  return s.erase ci.name

run_cmd do
  let env ← getEnv
  let some ruta ← IO.getEnv "H100_INVENTARIO" | throwError "Falta H100_INVENTARIO."
  let mut pendientes : Array Name := #[``H23.Terminal.certificado]
  let mut visitados : NameSet := {}
  let mut filas : Array (String × Json) := #[]
  while !pendientes.isEmpty do
    let n := pendientes.back!
    pendientes := pendientes.pop
    if visitados.contains n then continue
    visitados := visitados.insert n
    let some ci := env.checked.get.find? n | throwError "Declaración ausente: {n}"
    let referencias := (hijos ci).toArray.qsort Name.lt
    pendientes := pendientes ++ referencias
    let modIdx := env.getModuleIdxFor? n
    let modulo := modIdx.bind (fun i => env.header.moduleNames[i.toNat]?)
    filas := filas.push (n.toString, Json.mkObj [
      ("modulo", toJson (modulo.map Name.toString)),
      ("clase", toJson (clase ci)),
      ("usa", toJson (referencias.map Name.toString))])
  IO.FS.writeFile ruta (Json.mkObj filas.toList).compress
end H103.AuditoriaE

namespace H23.ControlTipoE
open H100.Circuito H21.Enunciado H11.Fuente
example :
    (∀ e p : Nat, 0<e → 0<p → (Emite e p ↔ ∃ w : Fin 45 → Positivo,
       ∀ i : Fin 28, let z := Fisico100.pares.leer i.val
                     let σ := Fisico100.asigna e p (fun j=>((w j).val:Int))
                     valor Fisico100.dag σ z.1=valor Fisico100.dag σ z.2)) ∧
    todos (fun i => (Fisico100.dag i).orden i) 8 0=true ∧
    recuento Fisico100.dag 8 0=(28,16,56) ∧
    (let n := recuento Fisico100.dag 8 0; n.1+n.2.1+n.2.2≤100) := H23.Terminal.certificado
end H23.ControlTipoE

#check H23.Terminal.certificado
#print H21.Enunciado.Positivo
