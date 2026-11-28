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
import Certificado117

namespace H23.Puerto
open H100.H22B H100.B4 H100.H2B

theorem datos117 {a b : Nat} {J : Int} {d : Datos29} (ha : 0<a) (hJ : 0<J)
    (hd : Literal117 a b J d) :
    d.z4=F (2*d.z0) (a+2*b) ∧ J*d.z23=(2*d.z0)^(a+1) ∧
    4*(2:Int)^(a+2*b)≤2*d.z0 := by
  obtain ⟨dom,eqs⟩ := hd
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
  let m := a+2*b+1
  let T := J*d.z23
  have hT : 0<T := Int.mul_pos hJ p23
  have eg0 : d.z0*d.z0-1=(m:Int)*(2+(m:Int))*(d.z1*d.z1) := e0
  have hg : Guarda m d.z0 d.z1 (J*d.z2) := ⟨p0,p1,Int.mul_pos hJ p2,
    (guardaNorma (m:Int) d.z0 d.z1).mp (by omega),by simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using e1⟩
  have hmi : (0:Int)<m := by exact_mod_cast (show 0<m by dsimp [m];omega)
  have hp := Int.mul_le_mul_of_nonneg_left (show 1≤d.z5 by omega) (Int.le_of_lt hmi)
  have hy := Int.mul_le_mul_of_nonneg_left (show 1≤d.z8 by omega) (Int.le_of_lt p4)
  have fix : Fija117 (d.z0+d.z4) m d.z6 d.z7 := by
    refine ⟨d.z9,d.z10,d.z12,d.z13,d.z14,d.z17,d.z18,⟨p9,p10,p12,p13,p14,p17,p18⟩,e4,e6,?_,e8,by simpa only [Int.add_comm] using e11,e12⟩
    unfold Norma
    rw [coef_eq117 _ _ _ e6]
    exact e7
  have ep : d.z4=(m:Int)*d.z5 := e3
  have anc := (H22.Certificado117.equivalencia _ _ _ m (by dsimp [m]; omega)
    (by omega) (by omega) (by omega) p6 p7).mp fix
  have margen := margenDesplazado T d.z26 d.z0 d.z4 d.z27 d.z28 hT p26 p28 e17 e18
  rw [moduloD_eq] at e16
  have resta : RestoPos (d.z19+(d.z0-d.z4)*d.z20) (2*((2*d.z0)*d.z4)-1) T := by
    refine ⟨d.z24,2*((2*d.z0)*d.z4)-1-T,p24,margen,hT,?_,rfl⟩
    dsimp [T]; grind
  exact identidades a b ha d.z0 d.z1 (J*d.z2) T d.z3 d.z4 d.z6 d.z7 d.z19 d.z20 hg
    p3 p4 p6 p7 p19 p20 e2 ⟨d.z5,p5,e3⟩ ⟨d.z8,p8,e5⟩ anc e13 ⟨d.z21,p21,e14⟩ (by omega) resta

end H23.Puerto
