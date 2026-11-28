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

namespace H23.Puente
open H11.Bloques H11.Calendario

theorem calendarioPar {R W J t u Gw j : Nat} (hr : 2≤R) (hw : 0<W)
    (pal : W=R*t) (alt : J=W*u) (geo : Gw*(R-1)=W-1) (pot : J=2^j) :
    ∃ H, 0<H ∧ R=2*H ∧ Gw%2=1 ∧ J%2=0 := by
  have f : R*(t*u)=2^j := by rw [←Nat.mul_assoc,←pal,←alt,pot]
  obtain ⟨d,rd⟩ := factorDeDos j R (t*u) f
  cases d with
  | zero => simp at rd; omega
  | succ d =>
    have r : R=2*(2^d) := by rw [rd,Nat.pow_succ,Nat.mul_comm]
    have rp : R%2=0 := by omega
    have wp : W%2=0 := by simp [pal,Nat.mul_mod,rp]
    have jp : J%2=0 := by simp [alt,Nat.mul_mod,wp]
    have rm : (R-1)%2=1 := by omega
    have wm : (W-1)%2=1 := by omega
    have g := congrArg (· % 2) geo
    simp only [Nat.mul_mod Gw (R-1) 2,rm,Nat.mul_one,Nat.mod_mod,wm] at g
    exact ⟨2^d,Nat.two_pow_pos _,r,g,jp⟩

theorem divideTransporte {b Gw : Nat} (hb : 0<b) (hg : Gw%2=1) (h : b &&& Gw=0) :
    ∃ c, 0<c ∧ b=2*c := by
  have par : b%2=0 := by
    by_cases contra : b%2=0
    · exact contra
    have rep : b=1+2*(b/2) := by omega
    have gs : Gw=1+2*(Gw/2) := by omega
    have z := (separa 1 1 1 (b/2) (Gw/2) (by decide) (by decide)).mp (by simpa only [Nat.pow_one,←rep,←gs] using h)
    simp at z
  exact ⟨b/2,by omega,by omega⟩

theorem bitBajo {L P : Nat} (hl : L%2=1) (hp : P%2=0) :
    ((L-1) &&& P=0) ↔ L &&& P=0 := by
  let l := L/2
  let p := P/2
  have hL : 1+2*l=L := by dsimp [l]; omega
  have hM : 0+2*l=L-1 := by omega
  have hP : 0+2*p=P := by dsimp [p]; omega
  have a := separa 1 0 0 l p (by decide) (by decide)
  have b := separa 1 1 0 l p (by decide) (by decide)
  simp only [Nat.pow_one,hM,hP,hL,Nat.and_zero, true_and] at a b
  exact a.trans b.symm

theorem limites {R W J t u Gw hi : Nat} (hr : 4≤R) (ht : 0<t) (hu : 0<u)
    (pal : W=R*t) (alt : J=W*u) (pos : 0<hi) :
    1<J ∧ J≤Gw+J*hi ∧ 3≤Gw+J*hi := by
  have r := Nat.le_mul_of_pos_right R ht
  have w := Nat.le_mul_of_pos_right W hu
  have j := Nat.le_mul_of_pos_right J pos
  omega

/-- Los cocientes altos pueden contener cualquier número fijo de niveles de Horner. -/
theorem puerto {Q : Prop} {R W J t u Gw c L P hi lo : Nat}
    (hr : 4≤R) (hw : 0<W) (pal : W=R*t) (alt : J=W*u) (geo : Gw*(R-1)=W-1)
    (l : L=Gw+J*hi) (p : P=2*c+J*lo) (tam : 3≤L)
    (ida : Q → (L-1) &&& P=0 ∧ ∃ j,J=2^j)
    (vuelta : 2≤L-1 → P%2=0 → (L-1) &&& P=0 → (∃ j,J=2^j) → Q) :
    Q ↔ L &&& P=0 ∧ ∃ j,J=2^j := by
  have paridades (j : Nat) (pot : J=2^j) : L%2=1 ∧ P%2=0 := by
    obtain ⟨_,_,_,gw,jp⟩ := calendarioPar (by omega) hw pal alt geo pot
    simp [l,p,Nat.add_mod,Nat.mul_mod,jp,gw]
  constructor
  · intro q
    obtain ⟨h,j,pot⟩ := ida q
    have par := paridades j pot
    exact ⟨(bitBajo par.1 par.2).mp h,j,pot⟩
  · rintro ⟨h,j,pot⟩
    have par := paridades j pot
    exact vuelta (by omega) par.2 ((bitBajo par.1 par.2).mpr h) ⟨j,pot⟩

end H23.Puente
