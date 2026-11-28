import Lean
import A21Base
import A21Foco
import A21Historia
import A21Marcas
import A21Paso
import A21Techo
import A2Bits
import A2Campos
import A2Transporte
import Ajuste117
import Anchos104
import Anexa23
import Aristas
import AristasBordes
import AristasCamino
import AristasDesdeJSON
import AristasExtremos
import AristasLectura
import AristasMascaras
import B22Ahorros
import B22Desempate
import B22Guarda
import B22Indices
import B22Literal32
import B22LiteralNuevo
import B22Nuevo
import B22Puerto
import B22Quinto
import B22Residuos
import B2Corte
import B2Literal
import B2Nucleo
import B2Pell
import B4
import B4DAG
import Balance
import BancosIniciales
import Bloques
import C21Bordes
import C21Mosaico
import C21Observacion
import C21Producto
import C21Seleccion
import C22Banco
import C22Campos
import C22Celdas
import C22Filas
import C22Foco
import C22Geometria
import C22Historia
import C22Paso
import C22Prefijo
import C22Recorte
import C22Techo
import C22TechoLectura
import CabPre104
import Calendario
import Calendario115
import Calendario22
import Campos104
import Campos23
import CarreraPasadas
import CarreraPrograma
import Celdas104
import Celdas23
import Circuito
import CircuitoBits
import CircuitoCalendario
import CircuitoSignos
import CircuitoSufijo
import Clasifica104
import CocientesA22
import Coeficientes104
import Coeficientes23
import Cola103
import Componentes22
import ComposicionPasos
import Conservacion
import ConstFis104
import ConstFis23
import Constantes21
import Contra100
import ContraEjemplo23
import Coordenadas21
import Corte
import D21Tres
import D22Entrada
import DesdeRaster104
import DesdeRaster23
import EXP01
import Ecuaciones102
import Ecuaciones103
import Enlace
import Entrada21
import Eqs117
import Especial
import Filas104
import FlujoSHR
import Fuente
import Guardas
import H2Algebra
import H2Banco40
import H2BloqueBits
import H2Candidato
import H2Carga
import H2Compara
import H2Escaner
import H2EspecialR
import H2Fichas
import H2FilaBits
import H2Operacion
import H2RegistroTabla
import H2Registros
import Hileras104
import Historia104
import Historica104
import Hojas521
import Inicio104
import InicioAnchos104
import Interprete
import InterpreteAcceso
import InterpreteMemoria
import InterpretePilas
import InterpreteSalida
import Lineas21
import MaquinaBanco
import MaquinaCabecera
import MaquinaCampos
import MaquinaDespacho
import MaquinaDestinos
import MaquinaInstruccion
import MaquinaLista
import MaquinaMovimientos
import MaquinaRestauracion
import MaquinaSimulacion
import MaquinaTransporte
import Marco
import MontajeAritmetica
import MontajeCircuito
import MontajeHojas
import MontajePerfil
import Mosaico162
import MosaicoLiteral
import Objetivo
import Operacion104
import Paridad116
import ParidadA22
import Pasos104
import Pell117
import Poda
import Prefijo
import PrefijoBandas
import PrefijoBase
import PrefijoCrudo
import PrefijoEnlace
import PrefijoHorner
import PrefijoLectura
import PrefijoRef
import Preludio104
import Proyeccion
import REGDigitos
import REGSublistas
import Rangos
import Rechazo
import Recorrido104
import RectPos115
import Rectangulo104
import Rectangulo21
import Residuo23
import SemPre104
import Semilla23
import Separacion
import SinCorte
import SufijoPositivo
import Tablas23
import Teorias22
import TestigosNaturales
import Trama21
import Transporte21
import Trayecto104
import Trayectoria
import Universal
import VinculoCampos104
import VinculoCampos23
import DatosSem23
import E21Puertos
import Enunciado21

namespace H23.Fisico100
open Lean Elab Term H100.Circuito H100.H22B H23.Mosaico H23.Mosaico.Constantes H23.Puerto
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 10000
private partial def arbol (α : Expr) (xs : Array Expr) (a b : Nat) : Expr :=
  if b≤a+1 then mkApp2 (Lean.mkConst ``Tabla.hoja) α xs[a]!
  else let m := (a+b)/2
       mkApp4 (Lean.mkConst ``Tabla.rama) α (mkNatLit m) (arbol α xs a m) (arbol α xs m b)

private def leerJson (ruta : String) : IO Json := do
  IO.ofExcept (Json.parse (← IO.FS.readFile ruta))

/-- Importación literal del nuevo JSON y de las 47 hojas variables del circuito. -/
elab "h100s% " selector:str : term => do
  let j ← leerJson "H100-2.3/via-b/combinado-100.json"
  let nombres : Array String := #["e", "p", "R", "W", "J", "gr", "gd", "t", "u", "Gw", "G", "I", "c", "Ib", "X", "Xb", "A", "z0", "z1", "z2", "z3", "z4", "z5", "z6", "z7", "z8", "z9", "z10", "z11", "z12", "z13", "z14", "z15", "z16", "z17", "z18", "z19", "z20", "z21", "z22", "z23", "z24", "z25", "z26", "z27", "z28", "cola"]
  let k ← IO.ofExcept (← IO.ofExcept (j.getObjVal? "k")).getNat?
  let c ← IO.ofExcept (← IO.ofExcept (j.getObjVal? "constantes")).getArr?
  let gs ← IO.ofExcept (← IO.ofExcept (j.getObjVal? "puertas")).getArr?
  let ps ← IO.ofExcept (← IO.ofExcept (j.getObjVal? "igualdades")).getArr?
  unless k==45 && nombres.size==k+2 && c.size==12 && gs.size==100 && ps.size==28 do
    throwError "dimensiones del circuito integrado"
  let n := Lean.mkConst ``Nat
  if selector.getString=="pares" then
    let filas ← IO.ofExcept (ps.mapM fun z => do
      let a ← z.getArr?
      unless a.size==2 do throw "aridad de comparación"
      let u ← a[0]!.getNat?
      let v ← a[1]!.getNat?
      unless u<159 && v<159 do throw "extremo inexistente"
      pure (mkApp4 (Lean.mkConst ``Prod.mk [.zero,.zero]) n n (mkNatLit u) (mkNatLit v)))
    return arbol (mkApp2 (Lean.mkConst ``Prod [.zero,.zero]) n n) filas 0 filas.size
  unless selector.getString=="nodos" do throwError "selector desconocido"
  let mut nodos := #[]
  for s in nombres do
    nodos := nodos.push (mkApp (Lean.mkConst ``Nodo.var) (mkStrLit s))
  for z in c do
    nodos := nodos.push (mkApp (Lean.mkConst ``Nodo.cte) (mkNatLit (← IO.ofExcept z.getNat?)))
  for z in gs do
    let a ← IO.ofExcept z.getArr?
    unless a.size==3 do throwError "aridad de puerta"
    let op ← IO.ofExcept a[0]!.getStr?
    let nombre ← match op with
      | "+" => pure ``Nodo.suma | "-" => pure ``Nodo.resta | "*" => pure ``Nodo.prod
      | _ => throwError "operación no permitida"
    let x ← IO.ofExcept a[1]!.getNat?
    let y ← IO.ofExcept a[2]!.getNat?
    unless x<nodos.size && y<nodos.size do throwError "referencia futura"
    nodos := nodos.push (mkApp2 (Lean.mkConst nombre) (mkNatLit x) (mkNatLit y))
  return arbol (Lean.mkConst ``Nodo) nodos 0 nodos.size

noncomputable def tabla : Tabla Nodo := h100s% "nodos"
noncomputable def pares : Tabla (Nat × Nat) := h100s% "pares"
noncomputable def dag : Nat → Nodo := H2.Literal.grafo tabla 159



theorem coste : recuento dag 8 0=(28,16,56) := by rfl
def asigna (e p : Nat) (w : Fin 45 → Int) : String → Int
  | "e" => e
  | "p" => p
  | "R" => w 0
  | "W" => w 1
  | "J" => w 2
  | "gr" => w 3
  | "gd" => w 4
  | "t" => w 5
  | "u" => w 6
  | "Gw" => w 7
  | "G" => w 8
  | "I" => w 9
  | "c" => w 10
  | "Ib" => w 11
  | "X" => w 12
  | "Xb" => w 13
  | "A" => w 14
  | "z0" => w 15
  | "z1" => w 16
  | "z2" => w 17
  | "z3" => w 18
  | "z4" => w 19
  | "z5" => w 20
  | "z6" => w 21
  | "z7" => w 22
  | "z8" => w 23
  | "z9" => w 24
  | "z10" => w 25
  | "z11" => w 26
  | "z12" => w 27
  | "z13" => w 28
  | "z14" => w 29
  | "z15" => w 30
  | "z16" => w 31
  | "z17" => w 32
  | "z18" => w 33
  | "z19" => w 34
  | "z20" => w 35
  | "z21" => w 36
  | "z22" => w 37
  | "z23" => w 38
  | "z24" => w 39
  | "z25" => w 40
  | "z26" => w 41
  | "z27" => w 42
  | "z28" => w 43
  | "cola" => w 44
  | _ => 0
def monta (x : Datos) (d : Datos29) (i : Fin 45) : Int :=
  match i.val with
  | 0 => (x.R:Int)
  | 1 => (x.W:Int)
  | 2 => (x.J:Int)
  | 3 => (x.gr:Int)
  | 4 => (x.gd:Int)
  | 5 => (x.t:Int)
  | 6 => (x.u:Int)
  | 7 => (x.Gw:Int)
  | 8 => (x.G:Int)
  | 9 => (x.I:Int)
  | 10 => (x.c:Int)
  | 11 => (x.Ib:Int)
  | 12 => (x.X:Int)
  | 13 => (x.Xb:Int)
  | 14 => (x.A:Int)
  | 15 => d.z0
  | 16 => d.z1
  | 17 => d.z2
  | 18 => d.z3
  | 19 => d.z4
  | 20 => d.z5
  | 21 => d.z6
  | 22 => d.z7
  | 23 => d.z8
  | 24 => d.z9
  | 25 => d.z10
  | 26 => d.z11
  | 27 => d.z12
  | 28 => d.z13
  | 29 => d.z14
  | 30 => d.z15
  | 31 => d.z16
  | 32 => d.z17
  | 33 => d.z18
  | 34 => d.z19
  | 35 => d.z20
  | 36 => d.z21
  | 37 => d.z22
  | 38 => d.z23
  | 39 => d.z24
  | 40 => d.z25
  | 41 => d.z26
  | 42 => d.z27
  | 43 => d.z28
  | _ => (x.cola:Int)
def exterior (w : Fin 45 → H21.Enunciado.Positivo) : Datos := ⟨(w 0).val,(w 1).val,(w 2).val,(w 3).val,(w 4).val,(w 5).val,(w 6).val,(w 7).val,(w 8).val,(w 9).val,(w 10).val,(w 11).val,(w 12).val,(w 13).val,(w 14).val,(w 44).val⟩
def interior (w : Fin 45 → H21.Enunciado.Positivo) : Datos29 := ⟨((w 15).val:Int),((w 16).val:Int),((w 17).val:Int),((w 18).val:Int),((w 19).val:Int),((w 20).val:Int),((w 21).val:Int),((w 22).val:Int),((w 23).val:Int),((w 24).val:Int),((w 25).val:Int),((w 26).val:Int),((w 27).val:Int),((w 28).val:Int),((w 29).val:Int),((w 30).val:Int),((w 31).val:Int),((w 32).val:Int),((w 33).val:Int),((w 34).val:Int),((w 35).val:Int),((w 36).val:Int),((w 37).val:Int),((w 38).val:Int),((w 39).val:Int),((w 40).val:Int),((w 41).val:Int),((w 42).val:Int),((w 43).val:Int)⟩
theorem fin45 (P : Fin 45 → Prop) : (∀ i, P i) ↔ H21.E.conj (fun n => P (OfNat.ofNat n)) 0 45 := by
  rw [←H21.E.enum]
  constructor
  · intro h j hj; exact h _
  · intro h i
    have hi := h i.val i.isLt
    exact (show (OfNat.ofNat (0+i.val) : Fin 45) = i from Fin.ext (by change (0+i.val)%45=i.val; simp [Nat.mod_eq_of_lt i.isLt])) ▸ hi

theorem recompone (w : Fin 45 → H21.Enunciado.Positivo) : monta (exterior w) (interior w)=(fun j=>((w j).val:Int)) := by
  funext i
  apply (fin45 (fun i => monta (exterior w) (interior w) i=((w i).val:Int))).mpr _ i
  repeat' constructor
theorem posExterior (w : Fin 45 → H21.Enunciado.Positivo) : Pos (exterior w) :=
  ⟨(w 0).property,(w 1).property,(w 2).property,(w 3).property,(w 4).property,(w 5).property,(w 6).property,(w 7).property,(w 8).property,(w 9).property,(w 10).property,(w 11).property,(w 12).property,(w 13).property,(w 14).property,(w 44).property⟩
theorem posInterior (w : Fin 45 → H21.Enunciado.Positivo) : Pos29 (interior w) :=
  ⟨Int.natCast_pos.mpr (w 15).property,Int.natCast_pos.mpr (w 16).property,Int.natCast_pos.mpr (w 17).property,Int.natCast_pos.mpr (w 18).property,Int.natCast_pos.mpr (w 19).property,Int.natCast_pos.mpr (w 20).property,Int.natCast_pos.mpr (w 21).property,Int.natCast_pos.mpr (w 22).property,Int.natCast_pos.mpr (w 23).property,Int.natCast_pos.mpr (w 24).property,Int.natCast_pos.mpr (w 25).property,Int.natCast_pos.mpr (w 26).property,Int.natCast_pos.mpr (w 27).property,Int.natCast_pos.mpr (w 28).property,Int.natCast_pos.mpr (w 29).property,Int.natCast_pos.mpr (w 30).property,Int.natCast_pos.mpr (w 31).property,Int.natCast_pos.mpr (w 32).property,Int.natCast_pos.mpr (w 33).property,Int.natCast_pos.mpr (w 34).property,Int.natCast_pos.mpr (w 35).property,Int.natCast_pos.mpr (w 36).property,Int.natCast_pos.mpr (w 37).property,Int.natCast_pos.mpr (w 38).property,Int.natCast_pos.mpr (w 39).property,Int.natCast_pos.mpr (w 40).property,Int.natCast_pos.mpr (w 41).property,Int.natCast_pos.mpr (w 42).property,Int.natCast_pos.mpr (w 43).property⟩
theorem positivos (x : Datos) (d : Datos29) (hx : Pos x) (hd : Pos29 d) : ∀ i, 0<monta x d i := by
  rw [fin45]
  change (0<(x.R:Int) ∧ 0<(x.W:Int) ∧ 0<(x.J:Int) ∧ 0<(x.gr:Int) ∧ 0<(x.gd:Int) ∧ 0<(x.t:Int) ∧ 0<(x.u:Int) ∧ 0<(x.Gw:Int) ∧ 0<(x.G:Int) ∧ 0<(x.I:Int) ∧ 0<(x.c:Int) ∧ 0<(x.Ib:Int) ∧ 0<(x.X:Int) ∧ 0<(x.Xb:Int) ∧ 0<(x.A:Int) ∧ 0<d.z0 ∧ 0<d.z1 ∧ 0<d.z2 ∧ 0<d.z3 ∧ 0<d.z4 ∧ 0<d.z5 ∧ 0<d.z6 ∧ 0<d.z7 ∧ 0<d.z8 ∧ 0<d.z9 ∧ 0<d.z10 ∧ 0<d.z11 ∧ 0<d.z12 ∧ 0<d.z13 ∧ 0<d.z14 ∧ 0<d.z15 ∧ 0<d.z16 ∧ 0<d.z17 ∧ 0<d.z18 ∧ 0<d.z19 ∧ 0<d.z20 ∧ 0<d.z21 ∧ 0<d.z22 ∧ 0<d.z23 ∧ 0<d.z24 ∧ 0<d.z25 ∧ 0<d.z26 ∧ 0<d.z27 ∧ 0<d.z28 ∧ 0<(x.cola:Int) ∧ True)
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩ := hx
  obtain ⟨q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28⟩ := hd
  exact ⟨Int.natCast_pos.mpr p0,Int.natCast_pos.mpr p1,Int.natCast_pos.mpr p2,Int.natCast_pos.mpr p3,Int.natCast_pos.mpr p4,Int.natCast_pos.mpr p5,Int.natCast_pos.mpr p6,Int.natCast_pos.mpr p7,Int.natCast_pos.mpr p8,Int.natCast_pos.mpr p9,Int.natCast_pos.mpr p10,Int.natCast_pos.mpr p11,Int.natCast_pos.mpr p12,Int.natCast_pos.mpr p13,Int.natCast_pos.mpr p14,q0,q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15,q16,q17,q18,q19,q20,q21,q22,q23,q24,q25,q26,q27,q28,Int.natCast_pos.mpr p15,trivial⟩
noncomputable def valH (e p : Nat) (x : Datos) (d : Datos29) := valor dag (asigna e p (monta x d))
private theorem sumaH {e p : Nat} {x : Datos} {d : Datos29} (i a b : Nat)
    (h : dag i = .suma a b) (ho : (dag i).orden i = true)
    {u v' : Int} (ha : valH e p x d a=u) (hb : valH e p x d b=v') :
    valH e p x d i=u+v' := by
  unfold valH at *
  rw [valor_ec _ _ _ ho,h,Nodo.eval,ha,hb]

private theorem restaH {e p : Nat} {x : Datos} {d : Datos29} (i a b : Nat)
    (h : dag i = .resta a b) (ho : (dag i).orden i = true)
    {u v' : Int} (ha : valH e p x d a=u) (hb : valH e p x d b=v') :
    valH e p x d i=u-v' := by
  unfold valH at *
  rw [valor_ec _ _ _ ho,h,Nodo.eval,ha,hb]

private theorem productoH {e p : Nat} {x : Datos} {d : Datos29} (i a b : Nat)
    (h : dag i = .prod a b) (ho : (dag i).orden i = true)
    {u v' : Int} (ha : valH e p x d a=u) (hb : valH e p x d b=v') :
    valH e p x d i=u*v' := by
  unfold valH at *
  rw [valor_ec _ _ _ ho,h,Nodo.eval,ha,hb]



section
variable (e p : Nat) (x : Datos) (d : Datos29) (hx : Pos x)
include hx
private theorem h0 : valH e p x d 0 = (e:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 0 (by rfl)).trans rfl
private theorem h1 : valH e p x d 1 = (p:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 1 (by rfl)).trans rfl
private theorem h2 : valH e p x d 2 = (x.R:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 2 (by rfl)).trans rfl
private theorem h3 : valH e p x d 3 = (x.W:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 3 (by rfl)).trans rfl
private theorem h4 : valH e p x d 4 = (x.J:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 4 (by rfl)).trans rfl
private theorem h5 : valH e p x d 5 = (x.gr:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 5 (by rfl)).trans rfl
private theorem h6 : valH e p x d 6 = (x.gd:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 6 (by rfl)).trans rfl
private theorem h7 : valH e p x d 7 = (x.t:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 7 (by rfl)).trans rfl
private theorem h8 : valH e p x d 8 = (x.u:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 8 (by rfl)).trans rfl
private theorem h9 : valH e p x d 9 = (x.Gw:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 9 (by rfl)).trans rfl
private theorem h10 : valH e p x d 10 = (x.G:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 10 (by rfl)).trans rfl
private theorem h11 : valH e p x d 11 = (x.I:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 11 (by rfl)).trans rfl
private theorem h12 : valH e p x d 12 = (x.c:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 12 (by rfl)).trans rfl
private theorem h13 : valH e p x d 13 = (x.Ib:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 13 (by rfl)).trans rfl
private theorem h14 : valH e p x d 14 = (x.X:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 14 (by rfl)).trans rfl
private theorem h15 : valH e p x d 15 = (x.Xb:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 15 (by rfl)).trans rfl
private theorem h16 : valH e p x d 16 = (x.A:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 16 (by rfl)).trans rfl
private theorem h17 : valH e p x d 17 = d.z0 :=
  (valor_ec dag (asigna e p (monta x d)) 17 (by rfl)).trans rfl
private theorem h18 : valH e p x d 18 = d.z1 :=
  (valor_ec dag (asigna e p (monta x d)) 18 (by rfl)).trans rfl
private theorem h19 : valH e p x d 19 = d.z2 :=
  (valor_ec dag (asigna e p (monta x d)) 19 (by rfl)).trans rfl
private theorem h20 : valH e p x d 20 = d.z3 :=
  (valor_ec dag (asigna e p (monta x d)) 20 (by rfl)).trans rfl
private theorem h21 : valH e p x d 21 = d.z4 :=
  (valor_ec dag (asigna e p (monta x d)) 21 (by rfl)).trans rfl
private theorem h22 : valH e p x d 22 = d.z5 :=
  (valor_ec dag (asigna e p (monta x d)) 22 (by rfl)).trans rfl
private theorem h23 : valH e p x d 23 = d.z6 :=
  (valor_ec dag (asigna e p (monta x d)) 23 (by rfl)).trans rfl
private theorem h24 : valH e p x d 24 = d.z7 :=
  (valor_ec dag (asigna e p (monta x d)) 24 (by rfl)).trans rfl
private theorem h25 : valH e p x d 25 = d.z8 :=
  (valor_ec dag (asigna e p (monta x d)) 25 (by rfl)).trans rfl
private theorem h26 : valH e p x d 26 = d.z9 :=
  (valor_ec dag (asigna e p (monta x d)) 26 (by rfl)).trans rfl
private theorem h27 : valH e p x d 27 = d.z10 :=
  (valor_ec dag (asigna e p (monta x d)) 27 (by rfl)).trans rfl
private theorem h29 : valH e p x d 29 = d.z12 :=
  (valor_ec dag (asigna e p (monta x d)) 29 (by rfl)).trans rfl
private theorem h30 : valH e p x d 30 = d.z13 :=
  (valor_ec dag (asigna e p (monta x d)) 30 (by rfl)).trans rfl
private theorem h31 : valH e p x d 31 = d.z14 :=
  (valor_ec dag (asigna e p (monta x d)) 31 (by rfl)).trans rfl
private theorem h34 : valH e p x d 34 = d.z17 :=
  (valor_ec dag (asigna e p (monta x d)) 34 (by rfl)).trans rfl
private theorem h35 : valH e p x d 35 = d.z18 :=
  (valor_ec dag (asigna e p (monta x d)) 35 (by rfl)).trans rfl
private theorem h36 : valH e p x d 36 = d.z19 :=
  (valor_ec dag (asigna e p (monta x d)) 36 (by rfl)).trans rfl
private theorem h37 : valH e p x d 37 = d.z20 :=
  (valor_ec dag (asigna e p (monta x d)) 37 (by rfl)).trans rfl
private theorem h38 : valH e p x d 38 = d.z21 :=
  (valor_ec dag (asigna e p (monta x d)) 38 (by rfl)).trans rfl
private theorem h39 : valH e p x d 39 = d.z22 :=
  (valor_ec dag (asigna e p (monta x d)) 39 (by rfl)).trans rfl
private theorem h40 : valH e p x d 40 = d.z23 :=
  (valor_ec dag (asigna e p (monta x d)) 40 (by rfl)).trans rfl
private theorem h41 : valH e p x d 41 = d.z24 :=
  (valor_ec dag (asigna e p (monta x d)) 41 (by rfl)).trans rfl
private theorem h43 : valH e p x d 43 = d.z26 :=
  (valor_ec dag (asigna e p (monta x d)) 43 (by rfl)).trans rfl
private theorem h44 : valH e p x d 44 = d.z27 :=
  (valor_ec dag (asigna e p (monta x d)) 44 (by rfl)).trans rfl
private theorem h45 : valH e p x d 45 = d.z28 :=
  (valor_ec dag (asigna e p (monta x d)) 45 (by rfl)).trans rfl
private theorem h46 : valH e p x d 46 = (x.cola:Int) :=
  (valor_ec dag (asigna e p (monta x d)) 46 (by rfl)).trans rfl
private theorem h47 : valH e p x d 47 = 1 :=
  (valor_ec dag (asigna e p (monta x d)) 47 (by rfl)).trans rfl
private theorem h48 : valH e p x d 48 = 2 :=
  (valor_ec dag (asigna e p (monta x d)) 48 (by rfl)).trans rfl
private theorem h49 : valH e p x d 49 = ((umbral:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 49 (by rfl)).trans rfl
private theorem h50 : valH e p x d 50 = ((K:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 50 (by rfl)).trans rfl
private theorem h51 : valH e p x d 51 = ((C0:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 51 (by rfl)).trans rfl
private theorem h52 : valH e p x d 52 = ((Ce:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 52 (by rfl)).trans rfl
private theorem h53 : valH e p x d 53 = ((Cs:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 53 (by rfl)).trans rfl
private theorem h54 : valH e p x d 54 = ((d2:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 54 (by rfl)).trans rfl
private theorem h55 : valH e p x d 55 = ((Ko:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 55 (by rfl)).trans rfl
private theorem h56 : valH e p x d 56 = ((Kt:Nat):Int) :=
  (valor_ec dag (asigna e p (monta x d)) 56 (by rfl)).trans rfl
private theorem h57 : valH e p x d 57 = 4 :=
  (valor_ec dag (asigna e p (monta x d)) 57 (by rfl)).trans rfl
private theorem h58 : valH e p x d 58 = 3 :=
  (valor_ec dag (asigna e p (monta x d)) 58 (by rfl)).trans rfl
private theorem minimo : 2≤umbral := by decide
attribute [local irreducible] umbral K C0 Ce Cs d2 Ko Kt
private theorem h59 : valH e p x d 59 = (2 * (x.c:Int)) :=
  (productoH 59 48 12 rfl rfl (h48 e p x d hx) (h12 e p x d hx))
private theorem h60 : valH e p x d 60 = ((x.R:Int) - ((umbral:Nat):Int)) :=
  (restaH 60 2 49 rfl rfl (h2 e p x d hx) (h49 e p x d hx))
private theorem h61 : valH e p x d 61 = ((e:Int) + (p:Int)) :=
  (sumaH 61 0 1 rfl rfl (h0 e p x d hx) (h1 e p x d hx))
private theorem h62 : valH e p x d 62 = (((e:Int) + (p:Int)) * ((e:Int) + (p:Int))) :=
  (productoH 62 61 61 rfl rfl (h61 e p x d hx) (h61 e p x d hx))
private theorem h63 : valH e p x d 63 = (entrada e p:Int) :=
  (sumaH 63 62 0 rfl rfl (h62 e p x d hx) (h0 e p x d hx)).trans (show ((((e:Int) + (p:Int)) * ((e:Int) + (p:Int))) + (e:Int)) = (entrada e p:Int) by simp only [entrada,H22.Pistas104.entrada,Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by decide] <;> ac_rfl)
private theorem h64 : valH e p x d 64 = ((x.R:Int) - (entrada e p:Int)) :=
  (restaH 64 2 63 rfl rfl (h2 e p x d hx) (h63 e p x d hx))
private theorem h65 : valH e p x d 65 = ((x.R:Int) * (x.t:Int)) :=
  (productoH 65 2 7 rfl rfl (h2 e p x d hx) (h7 e p x d hx))
private theorem h66 : valH e p x d 66 = ((x.W:Int) * (x.u:Int)) :=
  (productoH 66 3 8 rfl rfl (h3 e p x d hx) (h8 e p x d hx))
private theorem h67 : valH e p x d 67 = ((x.R:Int) - 1) :=
  (restaH 67 2 47 rfl rfl (h2 e p x d hx) (h47 e p x d hx))
private theorem h68 : valH e p x d 68 = ((x.Gw:Int) * ((x.R:Int) - 1)) :=
  (productoH 68 9 67 rfl rfl (h9 e p x d hx) (h67 e p x d hx))
private theorem h69 : valH e p x d 69 = ((x.W:Int) - 1) :=
  (restaH 69 3 47 rfl rfl (h3 e p x d hx) (h47 e p x d hx))
private theorem h70 : valH e p x d 70 = ((x.G:Int) * ((x.R:Int) - 1)) :=
  (productoH 70 10 67 rfl rfl (h10 e p x d hx) (h67 e p x d hx))
private theorem h71 : valH e p x d 71 = ((x.J:Int) - 1) :=
  (restaH 71 4 47 rfl rfl (h4 e p x d hx) (h47 e p x d hx))
private theorem h72 : valH e p x d 72 = ((x.R:Int) - 2) :=
  (restaH 72 2 48 rfl rfl (h2 e p x d hx) (h48 e p x d hx))
private theorem h73 : valH e p x d 73 = (((x.R:Int) - 2) * (x.c:Int)) :=
  (productoH 73 72 12 rfl rfl (h72 e p x d hx) (h12 e p x d hx))
private theorem h74 : valH e p x d 74 = ((entrada e p:Int) + (((x.R:Int) - 2) * (x.c:Int))) :=
  (sumaH 74 63 73 rfl rfl (h63 e p x d hx) (h73 e p x d hx))
private theorem h75 : valH e p x d 75 = ((x.I:Int) + (x.Ib:Int)) :=
  (sumaH 75 11 13 rfl rfl (h11 e p x d hx) (h13 e p x d hx))
private theorem h76 : valH e p x d 76 = ((x.X:Int) + (x.Xb:Int)) :=
  (sumaH 76 14 15 rfl rfl (h14 e p x d hx) (h15 e p x d hx))
private theorem h77 : valH e p x d 77 = (((K:Nat):Int) * (x.G:Int)) :=
  (productoH 77 50 10 rfl rfl (h50 e p x d hx) (h10 e p x d hx))
private theorem h78 : valH e p x d 78 = ((x.W:Int) * ((Cs:Nat):Int)) :=
  (productoH 78 3 53 rfl rfl (h3 e p x d hx) (h53 e p x d hx))
private theorem h79 : valH e p x d 79 = ((x.R:Int) * ((Ce:Nat):Int)) :=
  (productoH 79 2 52 rfl rfl (h2 e p x d hx) (h52 e p x d hx))
private theorem h80 : valH e p x d 80 = (((C0:Nat):Int) + ((x.R:Int) * ((Ce:Nat):Int))) :=
  (sumaH 80 51 79 rfl rfl (h51 e p x d hx) (h79 e p x d hx))
private theorem h81 : valH e p x d 81 = ((((C0:Nat):Int) + ((x.R:Int) * ((Ce:Nat):Int))) + ((x.W:Int) * ((Cs:Nat):Int))) :=
  (sumaH 81 80 78 rfl rfl (h80 e p x d hx) (h78 e p x d hx))
private theorem h82 : valH e p x d 82 = (x.campo:Int) :=
  (productoH 82 14 81 rfl rfl (h14 e p x d hx) (h81 e p x d hx)).trans (show ((x.X:Int) * ((((C0:Nat):Int) + ((x.R:Int) * ((Ce:Nat):Int))) + ((x.W:Int) * ((Cs:Nat):Int)))) = (x.campo:Int) by simp only [Datos.campo,H22.Pistas104.entrada,Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by decide] <;> ac_rfl)
private theorem h83 : valH e p x d 83 = ((x.G:Int) + (x.J:Int)) :=
  (sumaH 83 10 4 rfl rfl (h10 e p x d hx) (h4 e p x d hx))
private theorem h84 : valH e p x d 84 = (x.mascara:Int) :=
  (productoH 84 55 83 rfl rfl (h55 e p x d hx) (h83 e p x d hx)).trans (show (((Ko:Nat):Int) * ((x.G:Int) + (x.J:Int))) = (x.mascara:Int) by simp only [Datos.mascara,H22.Pistas104.entrada,Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by decide] <;> ac_rfl)
private theorem h85 : valH e p x d 85 = (((Kt:Nat):Int) * (x.G:Int)) :=
  (productoH 85 56 10 rfl rfl (h56 e p x d hx) (h10 e p x d hx))
private theorem h86 : valH e p x d 86 = ((((Kt:Nat):Int) * (x.G:Int)) + (x.A:Int)) :=
  (sumaH 86 85 16 rfl rfl (h85 e p x d hx) (h16 e p x d hx))
private theorem h87 : valH e p x d 87 = ((x.J:Int) * (x.A:Int)) :=
  (productoH 87 4 16 rfl rfl (h4 e p x d hx) (h16 e p x d hx))
private theorem h88 : valH e p x d 88 = (((x.J:Int) * (x.A:Int)) + (x.X:Int)) :=
  (sumaH 88 87 14 rfl rfl (h87 e p x d hx) (h14 e p x d hx))
private theorem h89 : valH e p x d 89 = ((x.J:Int) * (((x.J:Int) * (x.A:Int)) + (x.X:Int))) :=
  (productoH 89 4 88 rfl rfl (h4 e p x d hx) (h88 e p x d hx))
private theorem h90 : valH e p x d 90 = (x.L:Int) :=
  (sumaH 90 89 9 rfl rfl (h89 e p x d hx) (h9 e p x d hx)).trans (show (((x.J:Int) * (((x.J:Int) * (x.A:Int)) + (x.X:Int))) + (x.Gw:Int)) = (x.L:Int) by simp only [Datos.L,H22.Pistas104.entrada,Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by decide] <;> ac_rfl)
private theorem h91 : valH e p x d 91 = ((x.J:Int) * (x.mascara:Int)) :=
  (productoH 91 4 84 rfl rfl (h4 e p x d hx) (h84 e p x d hx))
private theorem h92 : valH e p x d 92 = (((x.J:Int) * (x.mascara:Int)) + (x.Xb:Int)) :=
  (sumaH 92 91 15 rfl rfl (h91 e p x d hx) (h15 e p x d hx))
private theorem h93 : valH e p x d 93 = ((x.J:Int) * (((x.J:Int) * (x.mascara:Int)) + (x.Xb:Int))) :=
  (productoH 93 4 92 rfl rfl (h4 e p x d hx) (h92 e p x d hx))
private theorem h94 : valH e p x d 94 = (x.P:Int) :=
  (sumaH 94 93 59 rfl rfl (h93 e p x d hx) (h59 e p x d hx)).trans (show (((x.J:Int) * (((x.J:Int) * (x.mascara:Int)) + (x.Xb:Int))) + (2 * (x.c:Int))) = (x.P:Int) by simp only [Datos.P,H22.Pistas104.entrada,Int.natCast_add,Int.natCast_mul,Int.natCast_one,show ((2:Nat):Int)=2 by decide] <;> ac_rfl)
private theorem h95 : valH e p x d 95 = (((d2:Nat):Int) * (x.I:Int)) :=
  (productoH 95 54 11 rfl rfl (h54 e p x d hx) (h11 e p x d hx))
private theorem h96 : valH e p x d 96 = ((x.Gw:Int) + (((d2:Nat):Int) * (x.I:Int))) :=
  (sumaH 96 9 95 rfl rfl (h9 e p x d hx) (h95 e p x d hx))
private theorem h97 : valH e p x d 97 = ((x.W:Int) * (x.cola:Int)) :=
  (productoH 97 3 46 rfl rfl (h3 e p x d hx) (h46 e p x d hx))
private theorem h98 : valH e p x d 98 = (((x.W:Int) * (x.cola:Int)) + ((x.Gw:Int) + (((d2:Nat):Int) * (x.I:Int)))) :=
  (sumaH 98 97 96 rfl rfl (h97 e p x d hx) (h96 e p x d hx))
private theorem h99 : valH e p x d 99 = (2 * (x.P:Int)) :=
  (productoH 99 48 94 rfl rfl (h48 e p x d hx) (h94 e p x d hx))
private theorem h100 : valH e p x d 100 = ((x.L:Int)+2*(x.P:Int)) :=
  (sumaH 100 90 99 rfl rfl (h90 e p x d hx) (h99 e p x d hx)).trans (show ((x.L:Int) + (2 * (x.P:Int))) = ((x.L:Int)+2*(x.P:Int)) by ac_rfl)
private theorem h101 : valH e p x d 101 = (2 + ((x.L:Int)+2*(x.P:Int))) :=
  (sumaH 101 48 100 rfl rfl (h48 e p x d hx) (h100 e p x d hx))
private theorem h102 : valH e p x d 102 = (((x.L:Int)+2*(x.P:Int)) * (2 + ((x.L:Int)+2*(x.P:Int)))) :=
  (productoH 102 100 101 rfl rfl (h100 e p x d hx) (h101 e p x d hx))
private theorem h103 : valH e p x d 103 = (d.z0 * d.z0) :=
  (productoH 103 17 17 rfl rfl (h17 e p x d hx) (h17 e p x d hx))
private theorem h104 : valH e p x d 104 = (d.z1 * d.z1) :=
  (productoH 104 18 18 rfl rfl (h18 e p x d hx) (h18 e p x d hx))
private theorem h105 : valH e p x d 105 = ((((x.L:Int)+2*(x.P:Int)) * (2 + ((x.L:Int)+2*(x.P:Int)))) * (d.z1 * d.z1)) :=
  (productoH 105 102 104 rfl rfl (h102 e p x d hx) (h104 e p x d hx))
private theorem h106 : valH e p x d 106 = ((x.J:Int) * d.z2) :=
  (productoH 106 4 19 rfl rfl (h4 e p x d hx) (h19 e p x d hx))
private theorem h107 : valH e p x d 107 = (((x.L:Int)+2*(x.P:Int)) * ((x.J:Int) * d.z2)) :=
  (productoH 107 100 106 rfl rfl (h100 e p x d hx) (h106 e p x d hx))
private theorem h108 : valH e p x d 108 = ((d.z0 * d.z0) - 1) :=
  (restaH 108 103 47 rfl rfl (h103 e p x d hx) (h47 e p x d hx))
private theorem h109 : valH e p x d 109 = (d.z3 * d.z3) :=
  (productoH 109 20 20 rfl rfl (h20 e p x d hx) (h20 e p x d hx))
private theorem h110 : valH e p x d 110 = (d.z4 * d.z4) :=
  (productoH 110 21 21 rfl rfl (h21 e p x d hx) (h21 e p x d hx))
private theorem h111 : valH e p x d 111 = (((d.z0 * d.z0) - 1) * (d.z4 * d.z4)) :=
  (productoH 111 108 110 rfl rfl (h108 e p x d hx) (h110 e p x d hx))
private theorem h112 : valH e p x d 112 = (1 + (((d.z0 * d.z0) - 1) * (d.z4 * d.z4))) :=
  (sumaH 112 47 111 rfl rfl (h47 e p x d hx) (h111 e p x d hx))
private theorem h113 : valH e p x d 113 = (((x.L:Int)+2*(x.P:Int)) * d.z5) :=
  (productoH 113 100 22 rfl rfl (h100 e p x d hx) (h22 e p x d hx))
private theorem h114 : valH e p x d 114 = (d.z0 + d.z4) :=
  (sumaH 114 17 21 rfl rfl (h17 e p x d hx) (h21 e p x d hx))
private theorem h115 : valH e p x d 115 = ((d.z0 + d.z4) * (d.z0 + d.z4)) :=
  (productoH 115 114 114 rfl rfl (h114 e p x d hx) (h114 e p x d hx))
private theorem h116 : valH e p x d 116 = (((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) :=
  (restaH 116 115 47 rfl rfl (h115 e p x d hx) (h47 e p x d hx))
private theorem h117 : valH e p x d 117 = (d.z6 * d.z6) :=
  (productoH 117 23 23 rfl rfl (h23 e p x d hx) (h23 e p x d hx))
private theorem h118 : valH e p x d 118 = (d.z7 * d.z7) :=
  (productoH 118 24 24 rfl rfl (h24 e p x d hx) (h24 e p x d hx))
private theorem h119 : valH e p x d 119 = ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z7 * d.z7)) :=
  (productoH 119 116 118 rfl rfl (h116 e p x d hx) (h118 e p x d hx))
private theorem h120 : valH e p x d 120 = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z7 * d.z7))) :=
  (sumaH 120 47 119 rfl rfl (h47 e p x d hx) (h119 e p x d hx))
private theorem h121 : valH e p x d 121 = (d.z4 * d.z8) :=
  (productoH 121 21 25 rfl rfl (h21 e p x d hx) (h25 e p x d hx))
private theorem h122 : valH e p x d 122 = (d.z9 * d.z9) :=
  (productoH 122 26 26 rfl rfl (h26 e p x d hx) (h26 e p x d hx))
private theorem h123 : valH e p x d 123 = (d.z10 * d.z10) :=
  (productoH 123 27 27 rfl rfl (h27 e p x d hx) (h27 e p x d hx))
private theorem h124 : valH e p x d 124 = ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10)) :=
  (productoH 124 116 123 rfl rfl (h116 e p x d hx) (h123 e p x d hx))
private theorem h125 : valH e p x d 125 = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) :=
  (sumaH 125 47 124 rfl rfl (h47 e p x d hx) (h124 e p x d hx))
private theorem h126 : valH e p x d 126 = ((d.z0 + d.z4) - 1) :=
  (restaH 126 114 47 rfl rfl (h114 e p x d hx) (h47 e p x d hx))
private theorem h127 : valH e p x d 127 = (((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) :=
  (productoH 127 126 124 rfl rfl (h126 e p x d hx) (h124 e p x d hx))
private theorem h128 : valH e p x d 128 = ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) - 2) :=
  (restaH 128 127 48 rfl rfl (h127 e p x d hx) (h48 e p x d hx))
private theorem h129 : valH e p x d 129 = ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) * ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) - 2)) :=
  (productoH 129 127 128 rfl rfl (h127 e p x d hx) (h128 e p x d hx))
private theorem h130 : valH e p x d 130 = (d.z12 * d.z12) :=
  (productoH 130 29 29 rfl rfl (h29 e p x d hx) (h29 e p x d hx))
private theorem h131 : valH e p x d 131 = (d.z13 * d.z13) :=
  (productoH 131 30 30 rfl rfl (h30 e p x d hx) (h30 e p x d hx))
private theorem h132 : valH e p x d 132 = (((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) * ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) - 2)) * (d.z13 * d.z13)) :=
  (productoH 132 129 131 rfl rfl (h129 e p x d hx) (h131 e p x d hx))
private theorem h133 : valH e p x d 133 = (1 + (((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) * ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) - 2)) * (d.z13 * d.z13))) :=
  (sumaH 133 47 132 rfl rfl (h47 e p x d hx) (h132 e p x d hx))
private theorem h134 : valH e p x d 134 = ((d.z7 * d.z7) * d.z14) :=
  (productoH 134 118 31 rfl rfl (h118 e p x d hx) (h31 e p x d hx))
private theorem h135 : valH e p x d 135 = (d.z9 * d.z17) :=
  (productoH 135 26 34 rfl rfl (h26 e p x d hx) (h34 e p x d hx))
private theorem h136 : valH e p x d 136 = ((d.z9 * d.z17) + d.z7) :=
  (sumaH 136 135 24 rfl rfl (h135 e p x d hx) (h24 e p x d hx))
private theorem h137 : valH e p x d 137 = (d.z7 * d.z18) :=
  (productoH 137 24 35 rfl rfl (h24 e p x d hx) (h35 e p x d hx))
private theorem h138 : valH e p x d 138 = (((x.L:Int)+2*(x.P:Int)) + (d.z7 * d.z18)) :=
  (sumaH 138 100 137 rfl rfl (h100 e p x d hx) (h137 e p x d hx))
private theorem h139 : valH e p x d 139 = (d.z19 * d.z19) :=
  (productoH 139 36 36 rfl rfl (h36 e p x d hx) (h36 e p x d hx))
private theorem h140 : valH e p x d 140 = (d.z20 * d.z20) :=
  (productoH 140 37 37 rfl rfl (h37 e p x d hx) (h37 e p x d hx))
private theorem h141 : valH e p x d 141 = ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z20 * d.z20)) :=
  (productoH 141 116 140 rfl rfl (h116 e p x d hx) (h140 e p x d hx))
private theorem h142 : valH e p x d 142 = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z20 * d.z20))) :=
  (sumaH 142 47 141 rfl rfl (h47 e p x d hx) (h141 e p x d hx))
private theorem h143 : valH e p x d 143 = (((x.L:Int)+2*(x.P:Int)) * d.z21) :=
  (productoH 143 100 38 rfl rfl (h100 e p x d hx) (h38 e p x d hx))
private theorem h144 : valH e p x d 144 = ((x.L:Int) + (((x.L:Int)+2*(x.P:Int)) * d.z21)) :=
  (sumaH 144 90 143 rfl rfl (h90 e p x d hx) (h143 e p x d hx))
private theorem h145 : valH e p x d 145 = (d.z6 - d.z20) :=
  (restaH 145 23 37 rfl rfl (h23 e p x d hx) (h37 e p x d hx))
private theorem h146 : valH e p x d 146 = (d.z0 - d.z4) :=
  (restaH 146 17 21 rfl rfl (h17 e p x d hx) (h21 e p x d hx))
private theorem h147 : valH e p x d 147 = ((d.z0 - d.z4) * (d.z0 - d.z4)) :=
  (productoH 147 146 146 rfl rfl (h146 e p x d hx) (h146 e p x d hx))
private theorem h148 : valH e p x d 148 = ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) :=
  (restaH 148 116 147 rfl rfl (h116 e p x d hx) (h147 e p x d hx))
private theorem h149 : valH e p x d 149 = ((d.z0 - d.z4) * d.z20) :=
  (productoH 149 146 37 rfl rfl (h146 e p x d hx) (h37 e p x d hx))
private theorem h150 : valH e p x d 150 = (((d.z0 - d.z4) * d.z20) + d.z19) :=
  (sumaH 150 149 36 rfl rfl (h149 e p x d hx) (h36 e p x d hx))
private theorem h151 : valH e p x d 151 = (((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) * d.z24) :=
  (productoH 151 148 41 rfl rfl (h148 e p x d hx) (h41 e p x d hx))
private theorem h152 : valH e p x d 152 = ((x.J:Int) * d.z23) :=
  (productoH 152 4 40 rfl rfl (h4 e p x d hx) (h40 e p x d hx))
private theorem h153 : valH e p x d 153 = ((((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) * d.z24) + ((x.J:Int) * d.z23)) :=
  (sumaH 153 151 152 rfl rfl (h151 e p x d hx) (h152 e p x d hx))
private theorem h154 : valH e p x d 154 = (4 * d.z26) :=
  (productoH 154 57 43 rfl rfl (h57 e p x d hx) (h43 e p x d hx))
private theorem h155 : valH e p x d 155 = ((4 * d.z26) - 3) :=
  (restaH 155 154 58 rfl rfl (h154 e p x d hx) (h58 e p x d hx))
private theorem h156 : valH e p x d 156 = (((4 * d.z26) - 3) * ((x.J:Int) * d.z23)) :=
  (productoH 156 155 152 rfl rfl (h155 e p x d hx) (h152 e p x d hx))
private theorem h157 : valH e p x d 157 = (((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) - (((4 * d.z26) - 3) * ((x.J:Int) * d.z23))) :=
  (restaH 157 148 156 rfl rfl (h148 e p x d hx) (h156 e p x d hx))
private theorem h158 : valH e p x d 158 = (((x.J:Int) * d.z23) - (((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) - (((4 * d.z26) - 3) * ((x.J:Int) * d.z23)))) :=
  (restaH 158 152 157 rfl rfl (h152 e p x d hx) (h157 e p x d hx))
def fila (i : Nat) := valH e p x d (pares.leer i).1=valH e p x d (pares.leer i).2
theorem interpreta : (∀ i<28, fila e p x d i) ↔
    H23.Mosaico.Exterior e p x ∧ Eqs102 (x.L:Int) ((x.L:Int)+2*(x.P:Int)) x.J d := by
  have f0 : fila e p x d 0 ↔ ((x.R:Int) - ((umbral:Nat):Int)) = (x.gr:Int) := by
    change (valH e p x d 60 = valH e p x d 5) ↔ _
    rw [h60 e p x d hx,h5 e p x d hx]
  have f1 : fila e p x d 1 ↔ ((x.R:Int) - (entrada e p:Int)) = (x.gd:Int) := by
    change (valH e p x d 64 = valH e p x d 6) ↔ _
    rw [h64 e p x d hx,h6 e p x d hx]
  have f2 : fila e p x d 2 ↔ ((x.R:Int) * (x.t:Int)) = (x.W:Int) := by
    change (valH e p x d 65 = valH e p x d 3) ↔ _
    rw [h65 e p x d hx,h3 e p x d hx]
  have f3 : fila e p x d 3 ↔ ((x.W:Int) * (x.u:Int)) = (x.J:Int) := by
    change (valH e p x d 66 = valH e p x d 4) ↔ _
    rw [h66 e p x d hx,h4 e p x d hx]
  have f4 : fila e p x d 4 ↔ ((x.Gw:Int) * ((x.R:Int) - 1)) = ((x.W:Int) - 1) := by
    change (valH e p x d 68 = valH e p x d 69) ↔ _
    rw [h68 e p x d hx,h69 e p x d hx]
  have f5 : fila e p x d 5 ↔ ((x.G:Int) * ((x.R:Int) - 1)) = ((x.J:Int) - 1) := by
    change (valH e p x d 70 = valH e p x d 71) ↔ _
    rw [h70 e p x d hx,h71 e p x d hx]
  have f6 : fila e p x d 6 ↔ ((entrada e p:Int) + (((x.R:Int) - 2) * (x.c:Int))) = (x.I:Int) := by
    change (valH e p x d 74 = valH e p x d 11) ↔ _
    rw [h74 e p x d hx,h11 e p x d hx]
  have f7 : fila e p x d 7 ↔ ((x.I:Int) + (x.Ib:Int)) = (x.Gw:Int) := by
    change (valH e p x d 75 = valH e p x d 9) ↔ _
    rw [h75 e p x d hx,h9 e p x d hx]
  have f8 : fila e p x d 8 ↔ ((x.X:Int) + (x.Xb:Int)) = (((K:Nat):Int) * (x.G:Int)) := by
    change (valH e p x d 76 = valH e p x d 77) ↔ _
    rw [h76 e p x d hx,h77 e p x d hx]
  have f9 : fila e p x d 9 ↔ ((((Kt:Nat):Int) * (x.G:Int)) + (x.A:Int)) = (x.campo:Int) := by
    change (valH e p x d 86 = valH e p x d 82) ↔ _
    rw [h86 e p x d hx,h82 e p x d hx]
  have f10 : fila e p x d 10 ↔ (x.X:Int) = (((x.W:Int) * (x.cola:Int)) + ((x.Gw:Int) + (((d2:Nat):Int) * (x.I:Int)))) := by
    change (valH e p x d 14 = valH e p x d 98) ↔ _
    rw [h14 e p x d hx,h98 e p x d hx]
  have f11 : fila e p x d 11 ↔ ((d.z0 * d.z0) - 1) = ((((x.L:Int)+2*(x.P:Int)) * (2 + ((x.L:Int)+2*(x.P:Int)))) * (d.z1 * d.z1)) := by
    change (valH e p x d 108 = valH e p x d 105) ↔ _
    rw [h108 e p x d hx,h105 e p x d hx]
  have f12 : fila e p x d 12 ↔ d.z1 = (((x.L:Int)+2*(x.P:Int)) * ((x.J:Int) * d.z2)) := by
    change (valH e p x d 18 = valH e p x d 107) ↔ _
    rw [h18 e p x d hx,h107 e p x d hx]
  have f13 : fila e p x d 13 ↔ (d.z3 * d.z3) = (1 + (((d.z0 * d.z0) - 1) * (d.z4 * d.z4))) := by
    change (valH e p x d 109 = valH e p x d 112) ↔ _
    rw [h109 e p x d hx,h112 e p x d hx]
  have f14 : fila e p x d 14 ↔ d.z4 = (((x.L:Int)+2*(x.P:Int)) * d.z5) := by
    change (valH e p x d 21 = valH e p x d 113) ↔ _
    rw [h21 e p x d hx,h113 e p x d hx]
  have f15 : fila e p x d 15 ↔ (d.z6 * d.z6) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z7 * d.z7))) := by
    change (valH e p x d 117 = valH e p x d 120) ↔ _
    rw [h117 e p x d hx,h120 e p x d hx]
  have f16 : fila e p x d 16 ↔ d.z7 = (d.z4 * d.z8) := by
    change (valH e p x d 24 = valH e p x d 121) ↔ _
    rw [h24 e p x d hx,h121 e p x d hx]
  have f17 : fila e p x d 17 ↔ (d.z9 * d.z9) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) := by
    change (valH e p x d 122 = valH e p x d 125) ↔ _
    rw [h122 e p x d hx,h125 e p x d hx]
  have f18 : fila e p x d 18 ↔ (d.z12 * d.z12) = (1 + (((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) * ((((d.z0 + d.z4) - 1) * ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z10 * d.z10))) - 2)) * (d.z13 * d.z13))) := by
    change (valH e p x d 130 = valH e p x d 133) ↔ _
    rw [h130 e p x d hx,h133 e p x d hx]
  have f19 : fila e p x d 19 ↔ d.z10 = ((d.z7 * d.z7) * d.z14) := by
    change (valH e p x d 27 = valH e p x d 134) ↔ _
    rw [h27 e p x d hx,h134 e p x d hx]
  have f20 : fila e p x d 20 ↔ d.z13 = ((d.z9 * d.z17) + d.z7) := by
    change (valH e p x d 30 = valH e p x d 136) ↔ _
    rw [h30 e p x d hx,h136 e p x d hx]
  have f21 : fila e p x d 21 ↔ d.z13 = (((x.L:Int)+2*(x.P:Int)) + (d.z7 * d.z18)) := by
    change (valH e p x d 30 = valH e p x d 138) ↔ _
    rw [h30 e p x d hx,h138 e p x d hx]
  have f22 : fila e p x d 22 ↔ (d.z19 * d.z19) = (1 + ((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) * (d.z20 * d.z20))) := by
    change (valH e p x d 139 = valH e p x d 142) ↔ _
    rw [h139 e p x d hx,h142 e p x d hx]
  have f23 : fila e p x d 23 ↔ d.z20 = ((x.L:Int) + (((x.L:Int)+2*(x.P:Int)) * d.z21)) := by
    change (valH e p x d 37 = valH e p x d 144) ↔ _
    rw [h37 e p x d hx,h144 e p x d hx]
  have f24 : fila e p x d 24 ↔ (d.z6 - d.z20) = d.z22 := by
    change (valH e p x d 145 = valH e p x d 39) ↔ _
    rw [h145 e p x d hx,h39 e p x d hx]
  have f25 : fila e p x d 25 ↔ (((d.z0 - d.z4) * d.z20) + d.z19) = ((((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) * d.z24) + ((x.J:Int) * d.z23)) := by
    change (valH e p x d 150 = valH e p x d 153) ↔ _
    rw [h150 e p x d hx,h153 e p x d hx]
  have f26 : fila e p x d 26 ↔ (((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) - (((4 * d.z26) - 3) * ((x.J:Int) * d.z23))) = d.z27 := by
    change (valH e p x d 157 = valH e p x d 44) ↔ _
    rw [h157 e p x d hx,h44 e p x d hx]
  have f27 : fila e p x d 27 ↔ (((x.J:Int) * d.z23) - (((((d.z0 + d.z4) * (d.z0 + d.z4)) - 1) - ((d.z0 - d.z4) * (d.z0 - d.z4))) - (((4 * d.z26) - 3) * ((x.J:Int) * d.z23)))) = d.z28 := by
    change (valH e p x d 158 = valH e p x d 45) ↔ _
    rw [h158 e p x d hx,h45 e p x d hx]
  rw [show (∀ i<28, fila e p x d i) ↔ H21.E.conj (fila e p x d) 0 28 by simpa using H21.E.enum (fila e p x d) 0 28]
  change (fila e p x d 0 ∧ fila e p x d 1 ∧ fila e p x d 2 ∧ fila e p x d 3 ∧ fila e p x d 4 ∧ fila e p x d 5 ∧ fila e p x d 6 ∧ fila e p x d 7 ∧ fila e p x d 8 ∧ fila e p x d 9 ∧ fila e p x d 10 ∧ fila e p x d 11 ∧ fila e p x d 12 ∧ fila e p x d 13 ∧ fila e p x d 14 ∧ fila e p x d 15 ∧ fila e p x d 16 ∧ fila e p x d 17 ∧ fila e p x d 18 ∧ fila e p x d 19 ∧ fila e p x d 20 ∧ fila e p x d 21 ∧ fila e p x d 22 ∧ fila e p x d 23 ∧ fila e p x d 24 ∧ fila e p x d 25 ∧ fila e p x d 26 ∧ fila e p x d 27 ∧ True) ↔ _
  rw [f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21,f22,f23,f24,f25,f26,f27]
  have hU : (2:Int)≤(umbral:Nat) := by exact_mod_cast (minimo x hx)
  have wh : 1≤x.W := hx.2.1
  have jh : 1≤x.J := hx.2.2.1
  have conv (a b : Nat) : ((a:Int)=(b:Int)) ↔ a=b := by omega
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,_⟩
    have rh : 2≤x.R := by have hh := hx.2.2.2.1; omega
    refine ⟨⟨hx,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · apply (conv _ _).mp
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide]
      omega
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h11
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h12
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h13
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h14
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h15
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h16
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h17
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h18
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h19
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h20
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h21
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h22
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h23
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h24
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h25
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h26
    · simp only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at h26 h27 ⊢
      omega
  · rintro ⟨co,b⟩
    have rh : 2≤x.R := by have hh := co.radio; omega
    obtain ⟨_,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10⟩ := co
    obtain ⟨h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27⟩ := b
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
    · have h := (conv _ _).mpr z0
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z1
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z2
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z3
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z4
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z5
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z6
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z7
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z8
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z9
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · have h := (conv _ _).mpr z10
      simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_sub (show 1≤x.R by omega),Int.natCast_sub wh,Int.natCast_sub jh,Int.natCast_sub rh,Int.natCast_one,show ((2:Nat):Int)=2 by decide] at h
      omega
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h11
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h12
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h13
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h14
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h15
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h16
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h17
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h18
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h19
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h20
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h21
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h22
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h23
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h24
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h25
    · simpa only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using h26
    · simp only [factor117,coef117,moduloD,H100.B4.D,Int.add_comm,Int.add_left_comm,Int.add_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at h26 h27 ⊢
      omega
end
end H23.Fisico100
