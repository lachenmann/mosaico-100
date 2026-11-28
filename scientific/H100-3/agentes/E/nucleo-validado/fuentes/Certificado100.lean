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
import CompletaSem23
import Datos104
import DatosSem23
import Emision23
import Enunciado21
import Fisico100
import LecturaSem23
import ModeloFis100

namespace H23.Terminal
open H100.Circuito H21.Enunciado H11.Fuente

theorem emision (e p : Nat) (he : 0<e) (hp : 0<p) :
    Emite e p ↔ ∃ w : Fin 45 → Positivo, Fisico100.satisface e p w := by
  rw [←Fisico100.modeloFisico]
  constructor
  · intro h
    obtain ⟨w,N,j,r,queda,dat,cota⟩ := Semilla.completoGlobal he hp h
    exact Mosaico.aModelo he hp j r queda dat cota
  · rintro ⟨x,hx⟩
    obtain ⟨w,N,j,r,dat⟩ := Mosaico.deModelo hx
    exact Semilla.sonidoSemilla he hp j r dat

theorem certificado :
    (∀ e p : Nat, 0<e → 0<p → (Emite e p ↔ ∃ w : Fin 45 → Positivo,
       ∀ i : Fin 28, let z := Fisico100.pares.leer i.val
                     let σ := Fisico100.asigna e p (fun j=>((w j).val:Int))
                     valor Fisico100.dag σ z.1=valor Fisico100.dag σ z.2)) ∧
    todos (fun i => (Fisico100.dag i).orden i) 8 0=true ∧
    recuento Fisico100.dag 8 0=(28,16,56) ∧
    (let n := recuento Fisico100.dag 8 0; n.1+n.2.1+n.2.2≤100) := by
  refine ⟨emision,Fisico100.orden,Fisico100.coste,?_⟩
  rw [Fisico100.coste] <;> decide

end H23.Terminal
