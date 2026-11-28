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
import Entrada104

namespace H22.Pistas104
open H11.Bloques H11.Balance H21.Fichas
private theorem bajo {R : Nat} (rp : 0<R) (k n : Nat) (pe : n<2^k) :
    valorBits R (k+1) n < geometrica R (k+1) := by
  induction k generalizing n with
  | zero =>
    have nn : n=0 := by simpa using pe
    subst n; simp [valorBits,palabra,packLista,geometrica]
  | succ k ih =>
    change (decide (n%2=1)).toNat+R*valorBits R (k+1) (n/2)<1+R*geometrica R (k+1)
    have hn : n/2<2^k := by rw [Nat.pow_succ] at pe; omega
    have h := Nat.mul_lt_mul_of_pos_left (ih _ hn) rp
    cases decide (n%2=1) <;> simp at * <;> omega

theorem cargaPos {d w v : Nat} (hd : 0<d) (hw : 0<w) (hv : 1<v)
    (vr : v<2^(d+1)) (pe : v<2^(w-1)) (f : Nat → Nat) (bits : ∀ i<w,f i≤1)
    (dato : v=pack 2 w f) :
    let R := 2^(d+1)
    let I := pack R w f
    let G := geometrica R w
    0<I ∧ I<G ∧ I &&& G=I ∧ ∃ b,0<b ∧ I=v+(2^d-1)*b ∧ b &&& G=0 := by
  intro R I G
  have e := (H22.Pistas.Entrada.carga d w v I hd hw vr).mpr ⟨f,bits,rfl,dato⟩
  obtain ⟨inc,b,eq,dis⟩ := e
  have pi : 0<I := by omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have vcan : I=valorBits R w v := by
    rw [dato,bitsDePack R w f bits]
  have small : I<G := by
    rw [vcan]
    dsimp [G]
    rw [hk]
    apply bajo (Nat.two_pow_pos _)
    simpa [hk] using pe
  have pb : 0<b := by
    apply Nat.pos_of_ne_zero
    intro bz
    have eq' : I=v := by simpa [bz] using eq
    have hR : 2≤R := Nat.one_lt_two_pow (show d+1≠0 by omega)
    have first : I%R=f 0 := by
      change (pack R w f)%R=f 0
      rw [hk]
      change (f 0+R*pack R k (fun i=>f (i+1)))%R=f 0
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by have := bits 0 hw; omega)]
    have b0 := bits 0 hw
    rw [eq',Nat.mod_eq_of_lt vr] at first
    omega
  exact ⟨pi,small,inc,b,pb,eq,dis⟩

end H22.Pistas104
