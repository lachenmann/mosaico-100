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
import Enunciado21
import Fisico100
import GeometriaFis100

namespace H23.Fisico100
open H100.Circuito H100.H22B H23.Mosaico H23.Mosaico.Constantes H23.Puerto H11.Bloques

def satisface (e p : Nat) (w : Fin 45 → H21.Enunciado.Positivo) : Prop :=
  ∀ i : Fin 28, let z := pares.leer i.val
                 let σ := asigna e p (fun j => ((w j).val:Int))
                 valor dag σ z.1=valor dag σ z.2

theorem orden : todos (fun i => (dag i).orden i) 8 0=true := by rfl

theorem modeloFisico (e p : Nat) :
    (∃ x, H23.Mosaico.Modelo e p x) ↔ ∃ w : Fin 45 → H21.Enunciado.Positivo, satisface e p w := by
  constructor
  · rintro ⟨x,co,xx,cc,aa,j,hj⟩
    obtain ⟨d,pd,eqs⟩ := (puerto co).mpr ⟨(separacion co hj).mpr ⟨xx,cc,aa⟩,j,hj⟩
    have pos := positivos x d co.pos pd
    let w (j : Fin 45) : H21.Enunciado.Positivo := ⟨(monta x d j).toNat,by have := pos j; omega⟩
    have wm : (fun j => ((w j).val:Int))=monta x d := by
      funext j
      exact Int.toNat_of_nonneg (Int.le_of_lt (pos j))
    refine ⟨w,?_⟩
    intro i
    simp only [wm]
    exact (interpreta e p x d co.pos).mpr ⟨co,eqs⟩ i.val i.isLt
  · rintro ⟨w,f⟩
    let x := exterior w
    let d := interior w
    have hx : Pos x := posExterior w
    have filas : ∀ i<28, fila e p x d i := by
      intro i hi
      unfold fila valH
      rw [show monta x d=(fun j=>((w j).val:Int)) from recompone w]
      exact f ⟨i,hi⟩
    obtain ⟨co,eqs⟩ := (interpreta e p x d hx).mp filas
    obtain ⟨bits,j,hj⟩ := (puerto co).mp ⟨d,posInterior w,eqs⟩
    obtain ⟨xx,cc,aa⟩ := (separacion co hj).mp bits
    exact ⟨x,co,xx,cc,aa,j,hj⟩

end H23.Fisico100
