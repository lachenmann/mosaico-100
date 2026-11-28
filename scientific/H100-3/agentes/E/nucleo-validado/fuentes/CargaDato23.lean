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
import Entrada104

namespace H23.CargaDato
open H11.Bloques H11.Balance H11.REGDigitos H21.Producto H23.Campos H23.Mosaico
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
attribute [local irreducible] Mosaico.Constantes.d2

private theorem cifra (a : Nat) (h : a≤1) : D^a=1+(D-1)*a := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with z|z <;> rw [z] <;> decide

private theorem mascara {d w : Nat} (f : Nat→Nat) (hf : ∀ i<w,f i≤1) :
    let R := 2^(d+1)
    pack R w f &&& geometrica R w=pack R w f := by
  intro R
  have rp : 1<R := Nat.one_lt_two_pow (by omega)
  have cap : ∀ i<w,f i<R := fun i h => Nat.lt_of_le_of_lt (hf i h) rp
  rw [←unidades]
  apply (andEmpaqueta (d+1) w (pack R w f) (fun _=>1) f
    (fun _ _=>rp) cap (rangoPack _ _ _ (by omega) cap)).mpr
  intro i hi
  rw [cifraPack _ _ _ (by omega) cap i hi]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hf i hi) with z|z <;> simp [z]

theorem lee {e p d w N : Nat} {x : Datos} (co : Exterior e p x)
    (j : Nat→Nat) (hd : 0<d) (hw : 0<w) (hN : w≤N)
    (rr : x.R=2^(d+1)) (ww : x.W=x.R^w) (gw : x.Gw=geometrica x.R w)
    (xs : x.X=pack (2^(d+1)) N (fun i=>D^(j i))) (lim : D<2^(d+1))
    (cd : Mosaico.Constantes.d2=D-1) (bit : ∀ i<w,j i≤1) (db : (2*x.c) &&& x.Gw=0) :
    entrada e p=pack 2 w j := by
  let R := 2^(d+1)
  change x.R=R at rr
  change x.X=pack R N _ at xs
  change D<R at lim
  have wN : w+(N-w)=N := by omega
  have fis := co.residuo
  rw [xs,ww,gw,rr,cd,←wN] at fis
  have hip : x.I≤geometrica R w := by
    have eq := co.sumaI
    rw [gw,rr] at eq
    omega
  have ii := Semilla.leeResiduo (t:=N-w) j (fun i=>D^j i) lim (by decide) bit hip
    (fun i hi=>cifra _ (bit i hi)) fis
  have ipc := mascara (d:=d) j bit
  change pack R w j &&& geometrica R w=pack R w j at ipc
  rw [←ii] at ipc
  have dv : entrada e p<R := by
    have eq := co.codigo
    have hp := co.pos.2.2.2.2.1
    omega
  have eq := co.datos
  have doble : R-2=2*(2^d-1) := by dsimp [R]; rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
  rw [rr,doble] at eq
  rw [gw,rr] at db
  have eq2 : x.I=entrada e p+(2^d-1)*(2*x.c) := by rw [eq]; ac_rfl
  obtain ⟨f,fb,iv,dt⟩ := (H22.Pistas.Entrada.carga d w (entrada e p) x.I hd hw dv).mp
    ⟨ipc,2*x.c,eq2,db⟩
  have rp : 1<R := Nat.one_lt_two_pow (by omega)
  have eqf := (inyecta R w (by omega) f j
    (fun i hi=>Nat.lt_of_le_of_lt (fb i hi) rp) (fun i hi=>Nat.lt_of_le_of_lt (bit i hi) rp)).mp (iv.symm.trans ii)
  exact dt.trans (extPack _ _ _ _ eqf)

end H23.CargaDato
