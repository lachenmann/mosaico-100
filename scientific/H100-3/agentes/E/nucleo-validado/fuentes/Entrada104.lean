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
import LecturaC22

namespace H22.Pistas.Entrada
open H11.Bloques H11.Balance
private theorem mascaraBits (n b f g : Nat) (hb : b<2^(n+1)) (hg : g<2^(n+1))
    (rel : 2*f+1=g+2^(n+1)) :
    b &&& g=0 ↔ ∃ c, b=2*c ∧ c &&& f=0 := by
  have pn := Nat.two_pow_pos n
  rw [Nat.pow_succ] at rel hg hb
  let u := g/2
  have gu : g=1+2*u := by dsimp [u]; omega
  have fu : f=u+2^n := by omega
  have hu : u<2^n := by omega
  let c := b/2
  let a := b%2
  have hb' : b=a+2*c := by dsimp [a,c]; omega
  have hc : c<2^n := by dsimp [c]; omega
  have ha : a<2 := by dsimp [a]; omega
  have low := separa 1 a 1 c u ha (by decide)
  simp only [Nat.pow_one,←gu,←hb'] at low
  have high := separa n c u 0 1 hc hu
  simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,←fu,Nat.zero_and,and_true] at high
  constructor
  · intro dis
    obtain ⟨dz,dc⟩ := low.mp dis
    have az : a=0 := by
      by_cases aa : a=1
      · simp [aa] at dz
      · omega
    exact ⟨c,by omega,high.mpr dc⟩
  · rintro ⟨k,hk,dd⟩
    have cc : c=k := by dsimp [c]; omega
    subst k
    exact low.mpr ⟨by simp [show a=0 by omega],high.mp dd⟩

theorem carga (d w v I : Nat) (hd : 0<d) (hw : 0<w) (hv : v<2^(d+1)) :
    let H := 2^d
    let R := 2^(d+1)
    let G := geometrica R w
    (I &&& G=I ∧ ∃ b, I=v+(H-1)*b ∧ b &&& G=0) ↔
      ∃ f : Nat → Nat, (∀ i<w, f i≤1) ∧ I=pack R w f ∧ v=pack 2 w f := by
  let H := 2^d
  let R := 2^(d+1)
  let W := R^w
  let G := geometrica R w
  have hr : 4≤R := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤d+1 by omega)
  have hR : R=2*H := by dsimp [R,H]; rw [Nat.pow_succ,Nat.mul_comm]
  have hg : G<W := by
    simpa only [Nat.one_mul] using H22.MosaicoC.escalar (R:=R) w (by omega) (show 1<R by omega)
  have ba := banda R w (by omega)
  change (R-1)*G+1=W at ba
  have rel : 2*(H*G)+1=G+W := by
    have su : R-1+1=R := by omega
    calc
      2*(H*G)+1=R*G+1 := by rw [hR]; ac_rfl
      _=(R-1+1)*G+1 := by rw [su]
      _=G+W := by rw [Nat.succ_mul,←ba]; omega
  have exp : W=2^((d+1)*w) := (Nat.pow_mul ..).symm
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos (show 0<d+1 by omega) hw))
  rw [en] at exp
  have hbnd (b : Nat) (eq : I=v+(H-1)*b) (ic : I &&& G=I) : b<W := by
    have ii : I≤G := ic ▸ Nat.and_le_right
    have lim := Nat.le_mul_of_pos_left b (show 0<H-1 by omega)
    omega
  have ax : 2*(H-1)=R-2 := by omega
  change (I &&& G=I ∧ ∃ b, I=v+(H-1)*b ∧ b &&& G=0) ↔ _
  have vieja : (I &&& G=I ∧ ∃ c, I=v+(R-2)*c ∧ c &&& (H*G)=0) ↔
     ∃ f : Nat → Nat, (∀ i<w, f i≤1) ∧ I=pack R w f ∧ v=pack 2 w f :=
    H2.A2.guardaTransporte d w v I hd hv
  apply Iff.trans _ vieja
  constructor
  · rintro ⟨ic,b,eq,ok⟩
    have h := mascaraBits n b (H*G) G (exp ▸ hbnd b eq ic) (exp ▸ hg) (exp ▸ rel)
    obtain ⟨c,hc,dis⟩ := h.mp ok
    exact ⟨ic,c,by rw [eq,hc,←ax]; ac_rfl,dis⟩
  · rintro ⟨ic,c,eq,dis⟩
    have eq2 : I=v+(H-1)*(2*c) := by rw [eq,←ax]; ac_rfl
    have h := mascaraBits n (2*c) (H*G) G (exp ▸ hbnd _ eq2 ic) (exp ▸ hg) (exp ▸ rel)
    exact ⟨ic,2*c,eq2,h.mpr ⟨c,rfl,dis⟩⟩

end H22.Pistas.Entrada

