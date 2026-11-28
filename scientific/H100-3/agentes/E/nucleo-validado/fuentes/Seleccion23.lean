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

namespace H23.Mosaico
open H21.Producto H23.Campos H23.Celdas H11.Bloques H11.Balance H11.REGDigitos
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536
def maskSel := H21.Producto.mascara D q (fun _=>true)
attribute [local irreducible] C0 Ce Cs d2 Ko Kt ficha
private theorem monotono (R n : Nat) (f g : Nat → Nat) (c : ∀ i<n, f i≤g i) :
    pack R n f≤pack R n g := by
  induction n generalizing f g with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (c 0 (by omega)) (Nat.mul_le_mul_left _ (ih _ _ (fun i hi => c (i+1) (by omega))))

private theorem estricto (R n : Nat) (f g : Nat → Nat) (np : 0<n) (c : ∀ i<n, f i<g i) :
    pack R n f<pack R n g := by
  cases n with
  | zero => omega
  | succ n =>
    exact Nat.add_lt_add_of_lt_of_le (c 0 (by omega)) (Nat.mul_le_mul_left _
      (monotono R n _ _ (fun i hi => Nat.le_of_lt (c (i+1) (by omega)))))

private theorem ultimo (R n : Nat) (f : Nat → Nat) (p : ∀ i<n+1, 0<f i) :
    R^n≤pack R (n+1) f := by
  induction n generalizing f with
  | zero => have base := p 0 (by omega); simp [pack]; omega
  | succ n ih =>
    have h := Nat.mul_le_mul_left R (ih (fun i => f (i+1)) (fun i hi => p (i+1) (by omega)))
    rw [Nat.pow_succ,Nat.mul_comm (R^n)]
    change _≤f 0+R*pack R (n+1) (fun i => f (i+1))
    omega

private theorem distinta (D n j : Nat) (dp : 0<D) (jn : j<n+2) :
    D^j<H21.Producto.mascara D (n+2) (fun _ => true) := by
  have est : D^j≤D^(n+1) := Nat.pow_le_pow_right dp (by omega)
  have p := Nat.pow_pos (n:=n) dp
  simp [H21.Producto.mascara,tipos,eleccion,List.range_succ]
  omega

theorem seleccion {w N : Nat} (f j : Nat → Nat) (ix : ∀ i<N,j i<q)
    (ras : Raster w N f (fun i=>ficha (j i))) (bits : ∀ i<w,f i≤1) (r : Nat)
    (hr : D^(6*q)≤2^r) :
    let R := 2^r
    let X := pack R N (fun i=>D^(j i))
    let U := maskSel*geometrica R N
    R^(N-1)≤X ∧ X<U ∧ X &&& U=X ∧
    (X*(C0+R*Ce+R^w*Cs)+d2*pack R w f) &&& (Ko*geometrica R (N+1))=Kt*geometrica R N := by
  intro R X U
  have hn : 0<N := Nat.lt_of_lt_of_le ras.ancho ras.alto
  have hd : 0<D := Nat.two_pow_pos _
  let g := fun i t => decide (t=j i)
  have sx : X=permiso D q R N g := by
    apply extPack
    intro i hi
    dsimp only [H21.Producto.mascara,g]
    rw [tiposUnicos _ _ (ix i hi)]
    simp [eleccion]
  have cota (i : Nat) (hi : i<N) : D^(j i)<maskSel :=
    distinta D 1287 (j i) hd (ix i hi)
  have hu : U=pack R N (fun _=>maskSel) := by
    simpa only [U,unidades,Nat.mul_one] using (packEscalar R N maskSel (fun _=>1)).symm
  have low : R^(N-1)≤X := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    change R^(N-1)≤pack R N _
    rw [hk]
    exact ultimo R k _ (fun i _=>Nat.pow_pos hd)
  have lt : X<U := by
    rw [hu]
    exact estricto R N _ _ hn cota
  have sel : X &&& U=X := by
    rw [hu]
    change X &&& permiso D q R N (fun _ _=>true)=X
    have sm := Nat.le_trans (Nat.pow_le_pow_right hd (by decide : q≤6*q)) hr
    exact (seleccionGlobal r 22 q N X (by decide) sm (fun _ _=>true)).mpr ⟨g,fun _ _ _ _ _=>rfl,sx⟩
  refine ⟨low,lt,sel,?_⟩
  have ids (i : Nat) (hi : i<N) : Indices q [j i] :=
    ⟨by simpa using ix i hi,show 1≤q from by decide⟩
  have board := (H23.Campos.producto r w N ras.ancho (fun i=>[j i]) f ids
    (fun i hi=>Nat.le_trans (bits i hi) (by decide)) hr).mpr (desdeRaster f j ix ras)
  simpa only [R,X,eleccion,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] using board

end H23.Mosaico
