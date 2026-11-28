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
import CargaDato23
import DatosSem23
import ModeloC22

namespace H23.Mosaico.PorPartes
open H11.Bloques H11.Balance H11.REGDigitos H11.Calendario H21.Producto
open H23.Campos
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
private theorem umbralPos : 4≤Constantes.umbral := by decide
attribute [local irreducible] Campos.C0 Campos.Ce Campos.Cs Campos.d2 Campos.Ko Campos.Kt
  Constantes.C0 Constantes.Ce Constantes.Cs Constantes.d2 Constantes.Ko Constantes.Kt
  Constantes.umbral Constantes.K

theorem calendario {e p : Nat} {x : Datos} (co : Exterior e p x) (pot : ∃ j,x.J=2^j) :
    ∃ d w N, 2≤d ∧ 0<w ∧ w≤N ∧ x.R=2^d ∧ x.W=x.R^w ∧ x.J=x.R^N ∧
      x.Gw=geometrica x.R w ∧ x.G=geometrica x.R N := by
  obtain ⟨j,hj⟩ := pot
  obtain ⟨_,pw,pj,_,_,pt,pu,_,_rest⟩ := co.pos
  have ub := umbralPos
  have hr : 4≤x.R := co.radio ▸ Nat.le_trans ub (Nat.le_add_right ..)
  obtain ⟨d,w,rd,ww,rr,rw_,_⟩ :=
    calendarioReal x.R x.W x.t x.Gw x.u j hr pt co.palabra co.geoW (hj ▸ co.altura)
  have juicio : x.J=x.R*(x.t*x.u) := by rw [co.altura,co.palabra,Nat.mul_assoc]
  obtain ⟨_,N,_,_,_,rN,_⟩ := calendarioReal x.R x.J _ x.G 1 j hr (Nat.mul_pos pt pu)
    juicio co.geoJ (by simp [hj])
  have le : x.R^w≤x.R^N := by
    rw [←rw_,←rN,co.altura]
    exact Nat.le_mul_of_pos_right x.W pu
  have wN : w≤N := by
    by_cases h : w≤N
    · exact h
    · have := Nat.pow_lt_pow_right (show 1<x.R by omega) (show N<w by omega)
      omega
  refine ⟨d,w,N,rd,ww,wN,rr,rw_,rN,?_,?_⟩
  · exact H22.MosaicoC.serie (by omega) (by simpa only [←rw_] using co.geoW)
  · exact H22.MosaicoC.serie (by omega) (by simpa only [←rN] using co.geoJ)

private theorem filaNula (R w : Nat) : pack R w (fun _=>0)=0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [pack,ih]


theorem seleccionDe {e p d N : Nat} {x : Datos} (co : Exterior e p x)
    (dx : x.X &&& x.Xb=0) (rr : x.R=2^(d+1)) (gg : x.G=geometrica x.R N)
    (ck : Constantes.K=mascara D q (fun _=>true)) (hr : D^(6*q)≤2^(d+1)) :
    ∃ g : Nat → Nat → Bool,x.X=pack (2^(d+1)) N (fun i=>mascara D q (g i)) := by
  let R := 2^(d+1)
  change x.R=R at rr
  have sm := Nat.le_trans (Nat.pow_le_pow_right (Nat.two_pow_pos 22) (by decide : q≤6*q)) hr
  have su : permiso D q R N (fun _ _=>true)=mascara D q (fun _=>true)*geometrica R N := by
    simpa [permiso,unidades] using packEscalar R N (mascara D q (fun _=>true)) (fun _=>1)
  have incl : x.X &&& permiso D q R N (fun _ _=>true)=x.X := by
    rw [su,←ck,←rr,←gg,permisoDisjunto,←co.sumaX]
    exact ⟨Nat.le_add_right ..,by simpa using dx⟩
  obtain ⟨g,_,sel⟩ := (seleccionGlobal (d+1) 22 q N x.X (by decide) sm (fun _ _=>true)).mp incl
  exact ⟨g,sel⟩

theorem observado {e p d w N : Nat} {x : Datos} (co : Exterior e p x)
    (da : x.A &&& x.mascara=0) (rr : x.R=2^(d+1)) (ww : x.W=x.R^w)
    (jj : x.J=x.R^N) (gg : x.G=geometrica x.R N) (hr : D^(6*q)≤2^(d+1))
    (c0 : Constantes.C0=Campos.C0) (ce : Constantes.Ce=Campos.Ce)
    (cs : Constantes.Cs=Campos.Cs) (ko : Constantes.Ko=Campos.Ko)
    (kt : Constantes.Kt=Campos.Kt) :
    (x.X*(C0+2^(d+1)*Ce+(2^(d+1))^w*Cs)) &&& (Ko*geometrica (2^(d+1)) (N+1))=
       Kt*geometrica (2^(d+1)) N := by
  let R := 2^(d+1)
  change x.R=R at rr
  have mh : x.mascara=Ko*geometrica R (N+1) := by
    unfold Datos.mascara
    rw [ko,gg,jj,rr,geometricaSuma]
    simp [geometrica]
  have tar : Constantes.Kt*x.G=Kt*geometrica R N := by rw [kt,gg,rr]
  have inT : (Constantes.Kt*x.G) &&& x.mascara=Constantes.Kt*x.G := by
    rw [mh,tar]
    simpa only [Kt,Ko,blanco,observador,Nat.one_mul,unidades] using
      blancoIncluido 22 (d+1) q 1 N M (by decide) (by decide) (by decide) hr
  have proj := (campoFisico x.campo x.mascara (Constantes.Kt*x.G) inT).mpr
     (by rw [←co.sumaA,Nat.add_sub_cancel_left]; exact ⟨Nat.le_add_right ..,da⟩)
  rw [tar,mh] at proj
  unfold Datos.campo at proj
  rw [c0,ce,cs,ww,rr] at proj
  exact proj


private theorem agregaNulo (Y m t A z : Nat) (pr : Y &&& m = t) (nulo : z=0) :
    (Y+A*z) &&& m = t := by rw [nulo,Nat.mul_zero,Nat.add_zero]; exact pr

theorem centrosDe {d w N X : Nat} (hw : 0<w) (hr : D^(6*q)≤2^(d+1))
    (g : Nat→Nat→Bool) (sel : X=pack (2^(d+1)) N (fun i=>mascara D q (g i)))
    (pr : (X*(C0+2^(d+1)*Ce+(2^(d+1))^w*Cs)) &&& (Ko*geometrica (2^(d+1)) (N+1))=
       Kt*geometrica (2^(d+1)) N) :
    H22.Campos.ObservacionesCortas N w M (caraO M ficha) (caraE ficha) (caraN M ficha)
        (caraS ficha) (fun i=>tipos q (g i)) (fun _=>0) := by
  let R := 2^(d+1)
  have f := agregaNulo _ _ _ Campos.d2 _ pr (filaNula R w)
  rw [sel] at f
  exact (producto (d+1) w N hw (fun i=>tipos q (g i)) (fun _=>0)
    (fun i _=>indTipos q (g i)) (fun _ _=>Nat.zero_le _) hr).mp f

theorem rastral {d w N X : Nat} (hw : 0<w) (hN : w≤N)
    (hr : D^(6*q)≤2^(d+1)) (g : Nat → Nat → Bool)
    (sel : X=pack (2^(d+1)) N (fun i=>mascara D q (g i)))
    (pr : (X*(C0+2^(d+1)*Ce+(2^(d+1))^w*Cs)) &&& (Ko*geometrica (2^(d+1)) (N+1))=
       Kt*geometrica (2^(d+1)) N) :
    ∃ j : Nat→Nat, Semilla.Raster0 w N j ∧ X=pack (2^(d+1)) N (fun i=>D^(j i)) := by
  have centros := centrosDe hw hr g sel pr
  obtain ⟨j,one,ras⟩ := Celdas.deCentros hw hN g (fun _=>0) centros
  have ix (i : Nat) (hi : i<N) : j i<q :=
    (indTipos q (g i)).color _ (by rw [one i hi]; simp)
  have sem := Enlace.aSemilla j ix ras
  have xs : X=pack (2^(d+1)) N (fun i=>D^(j i)) := by
    rw [sel]; apply extPack; intro i hi
    change eleccion D (tipos q (g i))=D^j i
    rw [one i hi]
    simp [eleccion]
  exact ⟨j,sem,xs⟩

theorem deModeloPartes
    (cl : Constantes.umbral=D^(6*q)) (ck : Constantes.K=mascara D q (fun _=>true))
    (c0 : Constantes.C0=Campos.C0) (ce : Constantes.Ce=Campos.Ce)
    (cs : Constantes.Cs=Campos.Cs) (cd : Constantes.d2=D-1)
    (ko : Constantes.Ko=Campos.Ko) (kt : Constantes.Kt=Campos.Kt)
    {e p : Nat} {x : Datos} (mx : Modelo e p x) :
    ∃ w N j, Semilla.Raster0 w N j ∧ entrada e p=pack 2 w j := by
  obtain ⟨co,dx,db,da,pot⟩ := mx
  obtain ⟨a,w,N,ha,hw,hN,rr,ww,jj,gw,gg⟩ := calendario co pot
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a≠0 by omega)
  have hd : 0<d := Nat.le_of_succ_le_succ ha
  let R := 2^(d+1)
  change x.R=R at rr

  have hr : D^(6*q)≤R := by rw [←rr,co.radio,cl]; exact Nat.le_add_right ..
  obtain ⟨g,sel⟩ := seleccionDe co dx rr gg ck hr
  have pr := observado co da rr ww jj gg hr c0 ce cs ko kt
  obtain ⟨j,sem,xs⟩ := rastral (d:=d) hw hN hr g sel pr
  have bit (i : Nat) (hi : i<w) : j i≤1 := Nat.le_of_lt_succ (Semilla.inicial sem hi)
  have salto := Nat.pow_lt_pow_right (by decide : 1<D) (by decide : 1<6*q)
  have lim : D<R := Nat.lt_of_lt_of_le (by simpa only [Nat.pow_one] using salto) hr
  exact ⟨w,N,j,sem,H23.CargaDato.lee co j hd hw hN rr ww gw xs lim cd bit db⟩

theorem deModeloCoef (coef :
    [Constantes.umbral,Constantes.K,Constantes.C0,Constantes.Ce,Constantes.Cs,Constantes.d2,Constantes.Ko,Constantes.Kt]=
    [D^(6*q),H21.Producto.mascara D q (fun _=>true),Campos.C0,Campos.Ce,Campos.Cs,D-1,Campos.Ko,Campos.Kt])
    {e p : Nat} {x : Datos} (mx : Modelo e p x) :
    ∃ w N j, Semilla.Raster0 w N j ∧ entrada e p=pack 2 w j := by

  obtain ⟨cl,h1⟩ := List.cons.inj coef
  obtain ⟨ck,h2⟩ := List.cons.inj h1
  obtain ⟨c0,h3⟩ := List.cons.inj h2
  obtain ⟨ce,h4⟩ := List.cons.inj h3
  obtain ⟨cs,h5⟩ := List.cons.inj h4
  obtain ⟨cd,h6⟩ := List.cons.inj h5
  obtain ⟨ko,h7⟩ := List.cons.inj h6
  exact deModeloPartes cl ck c0 ce cs cd ko (List.cons.inj h7).1 mx

end H23.Mosaico.PorPartes
