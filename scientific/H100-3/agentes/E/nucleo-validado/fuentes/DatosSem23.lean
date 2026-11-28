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
import Datos104

namespace H23.Mosaico
open Constantes

structure Datos where
  R : Nat
  W : Nat
  J : Nat
  gr : Nat
  gd : Nat
  t : Nat
  u : Nat
  Gw : Nat
  G : Nat
  I : Nat
  c : Nat
  Ib : Nat
  X : Nat
  Xb : Nat
  A : Nat
  cola : Nat

namespace Datos
def campo (x : Datos) := x.X*(C0+x.R*Ce+x.W*Cs)
def mascara (x : Datos) := Ko*(x.G+x.J)
def L (x : Datos) := x.Gw+x.J*(x.X+x.J*x.A)
def P (x : Datos) := 2*x.c+x.J*(x.Xb+x.J*x.mascara)
end Datos
abbrev entrada := H22.Pistas104.entrada
def Pos (x : Datos) := 0<x.R ∧ 0<x.W ∧ 0<x.J ∧ 0<x.gr ∧ 0<x.gd ∧ 0<x.t ∧
  0<x.u ∧ 0<x.Gw ∧ 0<x.G ∧ 0<x.I ∧ 0<x.c ∧ 0<x.Ib ∧ 0<x.X ∧ 0<x.Xb ∧ 0<x.A ∧ 0<x.cola
structure Exterior (e p : Nat) (x : Datos) : Prop where
  pos : Pos x
  radio : x.R=umbral+x.gr
  codigo : x.R=entrada e p+x.gd
  palabra : x.W=x.R*x.t
  altura : x.J=x.W*x.u
  geoW : x.Gw*(x.R-1)=x.W-1
  geoJ : x.G*(x.R-1)=x.J-1
  datos : x.I=entrada e p+(x.R-2)*x.c
  sumaI : x.I+x.Ib=x.Gw
  sumaX : x.X+x.Xb=K*x.G
  sumaA : Kt*x.G+x.A=x.campo
  residuo : x.X=x.W*x.cola+(x.Gw+d2*x.I)

def Modelo (e p : Nat) (x : Datos) := Exterior e p x ∧ x.X &&& x.Xb=0 ∧
  (2*x.c) &&& x.Gw=0 ∧ x.A &&& x.mascara=0 ∧ ∃ j : Nat,x.J=2^j
end H23.Mosaico
