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
import CargaPos104
import D22Campo
import Datos104
import DatosSem23
import Puente23
import Seleccion23

namespace H23.Mosaico
open H11.Bloques H11.Balance H11.REGDigitos H21.Producto H23.Campos
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
private theorem coeficienteSurPositivo : 0<Constantes.Cs := by decide
attribute [local irreducible] Campos.C0 Campos.Ce Campos.Cs Campos.d2 Campos.Ko Campos.Kt
  Constantes.umbral Constantes.K Constantes.C0 Constantes.Ce Constantes.Cs
  Constantes.d2 Constantes.Ko Constantes.Kt

private theorem serie (R n : Nat) (hr : 0<R) : geometrica R n*(R-1)=R^n-1 := by
  have h:=banda R n hr
  rw [Nat.mul_comm] at h
  omega

private theorem ceros (R w : Nat) : pack R w (fun _=>0)=0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [pack,ih]

theorem aModelo {e p w N : Nat} (he : 0<e) (hp : 0<p) (j : Nat→Nat)
    (r : Semilla.Raster0 w N j) (queda : w<N) (dato : entrada e p=pack 2 w j)
    (ancho : entrada e p<2^(w-1)) : ∃ x,Modelo e p x := by
  let d := max (max Constantes.umbral Constantes.Kt) (entrada e p)+1
  let R := 2^(d+1)
  let W := R^w
  let J := R^N
  let Gw := geometrica R w
  let G := geometrica R N
  let I := pack R w j
  let X := pack R N (fun i=>D^(j i))
  let U := Constantes.K*G
  let Y := X*(Constantes.C0+R*Constantes.Ce+W*Constantes.Cs)
  let T := Constantes.Kt*G
  let cola := pack R (N-w) (fun i=>D^(j (w+i)))
  have hn : 0<N := by omega
  have hw := r.ancho
  have rp : 0<R := Nat.two_pow_pos _
  have wp : 0<W := Nat.pow_pos rp
  have jp : 0<J := Nat.pow_pos rp
  have ru : Constantes.umbral<R := Nat.lt_of_le_of_lt (by dsimp [d]; omega : Constantes.umbral≤d+1) Nat.lt_two_pow_self
  have kt : Constantes.Kt<R := Nat.lt_of_le_of_lt (by dsimp [d]; omega : Constantes.Kt≤d+1) Nat.lt_two_pow_self
  have dv : entrada e p<R := Nat.lt_of_le_of_lt (by dsimp [d]; omega : entrada e p≤d+1) Nat.lt_two_pow_self
  have ds : 0<d := Nat.zero_lt_succ _
  have vorig : 1<entrada e p := by
    have ml := Nat.le_mul_of_pos_left (e+p) (show 0<e+p by omega)
    unfold entrada H22.Pistas104.entrada
    omega
  have bit (i : Nat) (hi : i<w) : j i≤1 := by have := Semilla.inicial r hi; omega
  obtain ⟨ip,il,_,b,bp,eb,dis⟩ := H22.Pistas104.cargaPos ds hw vorig dv ancho j bit dato
  change 0<I at ip
  change I<Gw at il
  change b &&& Gw=0 at dis
  have gwpar : Gw%2=1 := by
    obtain ⟨u,s⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
    dsimp [Gw]; rw [s]; simp [geometrica,R,Nat.pow_succ,Nat.mul_mod,Nat.add_mod]
  obtain ⟨c,cp,bc⟩ := H23.Puente.divideTransporte bp gwpar dis
  have doble : R-2=2*(2^d-1) := by dsimp [R]; rw [Nat.pow_succ]; have := Nat.two_pow_pos d; omega
  have carg : I=entrada e p+(R-2)*c := by
    rw [doble]; change I=entrada e p+(2^d-1)*b at eb; rw [eb,bc]; ac_rfl
  have cc := Constantes.coeficientes
  simp only [List.cons.injEq,and_true] at cc
  obtain ⟨cl,ck,c0,ce,cs,cd,ko,tt⟩ := cc
  have rr : D^(6*q)≤R := by rw [←cl]; exact Nat.le_of_lt ru
  obtain ⟨xl,xu,xd,proj⟩ := seleccion (fun _=>0) j r.indice (Enlace.deSemilla j r)
    (fun _ _=>by decide) (d+1) rr
  change R^(N-1)≤X at xl
  change X<maskSel*geometrica R N at xu
  change X &&& (maskSel*geometrica R N)=X at xd
  change Constantes.K=maskSel at ck
  rw [←ck] at xu xd
  change X<U at xu
  change X &&& U=X at xd
  change (X*(C0+R*Ce+W*Cs)+d2*pack R w (fun _=>0)) &&& (Ko*geometrica R (N+1))=Kt*G at proj
  rw [ceros,Nat.mul_zero,Nat.add_zero,←c0,←ce,←cs,←ko,←tt,H11.REGDigitos.franja] at proj
  change Y &&& (Constantes.Ko*(G+J))=T at proj
  have cspos : 0<Constantes.Cs := coeficienteSurPositivo
  have wr : R≤W := by simpa only [Nat.pow_one] using Nat.pow_le_pow_right rp hw
  have mult := Nat.le_mul_of_pos_right W cspos
  have coef : R≤Constantes.C0+R*Constantes.Ce+W*Constantes.Cs := by omega
  have ylow := Nat.mul_le_mul xl coef
  rw [←Nat.pow_succ,show (N-1).succ=N by omega] at ylow
  have tlow : T<J := H22.DCampo.menor N rp kt
  have ty : T<Y := Nat.lt_of_lt_of_le tlow ylow
  have tsub : T &&& (Constantes.Ko*(G+J))=T := by rw [←proj,Nat.and_assoc,Nat.and_self]
  have da := ((campoFisico Y (Constantes.Ko*(G+J)) T tsub).mp proj).2
  have xd' := (permisoDisjunto X U).mp xd
  have xpos : 0<X := Nat.lt_of_lt_of_le (Nat.pow_pos rp) xl
  have colpos : 0<cola := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show N-w≠0 by omega)
    dsimp [cola]; rw [hk]; exact Nat.add_pos_left (Nat.pow_pos (by decide : 0<D)) _
  have pri (i : Nat) (hi : i<w) : D^(j i)=1+(D-1)*j i := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (bit i hi) with z|z <;> rw [z] <;> decide
  have resid := Semilla.formaResiduo (t:=N-w) (R:=R) j (fun i=>D^j i) pri
  rw [show w+(N-w)=N by omega] at resid
  let x : Datos := ⟨R,W,J,R-Constantes.umbral,R-entrada e p,R^(w-1),R^(N-w),Gw,G,
    I,c,Gw-I,X,U-X,Y-T,cola⟩
  have pos : Pos x := ⟨rp,wp,jp,Nat.sub_pos_of_lt ru,Nat.sub_pos_of_lt dv,Nat.pow_pos rp,
    Nat.pow_pos rp,Nat.lt_of_lt_of_le hw (filas R w rp),Nat.lt_of_lt_of_le hn (filas R N rp),
    ip,cp,Nat.sub_pos_of_lt il,xpos,Nat.sub_pos_of_lt xu,Nat.sub_pos_of_lt ty,colpos⟩
  have co : Exterior e p x := by
    refine ⟨pos,?_,?_,?_,?_,serie R w rp,serie R N rp,carg,?_,?_,?_,?_⟩
    · exact (Nat.add_sub_of_le (Nat.le_of_lt ru)).symm
    · exact (Nat.add_sub_of_le (Nat.le_of_lt dv)).symm
    · change R^w=R*R^(w-1); rw [←Nat.pow_succ',show (w-1).succ=w by omega]
    · change R^N=R^w*R^(N-w); rw [←Nat.pow_add,Nat.add_sub_of_le r.alto]
    · exact Nat.add_sub_of_le (Nat.le_of_lt il)
    · exact Nat.add_sub_of_le (Nat.le_of_lt xu)
    · exact Nat.add_sub_of_le (Nat.le_of_lt ty)
    · change X=W*cola+(Gw+Constantes.d2*I); rw [cd]; exact resid
  exact ⟨x,co,xd'.2,bc ▸ dis,da,(d+1)*N,(Nat.pow_mul ..).symm⟩

end H23.Mosaico
