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
import Datos104

namespace H23.Semilla
open H22 H22.Pistas H22.Pistas104 H11.Fuente H11.Balance H21.Fichas
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem sonidoSemilla {e p w N : Nat} (he : 0<e) (hp : 0<p) (j : Nat → Nat)
    (r : Raster0 w N j) (dato : entrada e p=pack 2 w j) : H11.Fuente.Emite e p := by
  obtain ⟨K,f,k,id,_,raster⟩ := quitaFila r
  have bit (i : Nat) (hi : i<w) := (id i hi).2
  have dat : entrada e p=pack 2 w f :=
    dato.trans (extPack _ _ _ _ (fun i hi=>(id i hi).1.symm))
  obtain ⟨r⟩ := Hileras.extrae raster bit
  have ini := r.paso 0 r.positivo
  rw [r.primera] at ini
  simp only [ite_true,Nat.zero_add] at ini
  have bits : ∀ n∈(List.range w).map f,n≤1 := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    exact bit _ (List.mem_range.mp hi)
  have dato : packLista 2 ((List.range w).map f)=entrada e p := by
    rw [packListaInd,List.length_map,List.length_range,dat]
    apply extPack
    intro i hi
    simp [hi]
  obtain ⟨k,c,eq⟩ := Inicio.desdeBarrido ini bits dato
  have mismo : Inicio.bancoIni (entrada e p)=Sem.banco4 (Historia.entrada e p) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
  rw [mismo] at c eq
  exact Historia.porFilas r k c eq he hp

private theorem bancoInicio (d : Nat) : Inicio.bancoIni d=Sem.banco4 ⟨213,d,0,0,0⟩ := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl

theorem completoSemilla {e p : Nat} (he : 0<e) (hp : 0<p) (em : H11.Fuente.Emite e p) :
    ∃ w K, ∃ j : Nat → Nat, Raster0 w (w+K) j ∧ entrada e p=pack 2 w j ∧
      entrada e p<2^(w-1) := by
  have ex := H22.Pistas.Rectangulo.desdeEmision he hp em
  obtain ⟨u,historica⟩ := ex
  obtain ⟨B,tr⟩ := Pistas.Pasos.acotada e p
  let m := u+B+entrada e p
  let w := 40*(m+2)
  have ancho : 0<w := by dsimp [w]; omega
  have pot : m+2<2^(m+2) := Nat.lt_two_pow_self
  have cap : entrada e p<2^(m+2) := by dsimp [m] at pot ⊢; omega
  have bcap : B≤2^((m+1)+1) := Nat.le_trans (show B≤m+2 by dsimp [m]; omega) (Nat.le_of_lt pot)
  have uk : u≤m+1 := by dsimp [m]; omega
  obtain ⟨h,old⟩ := historica (m+1) uk
  have fin : ∃ h,Rectangulo.Filas w 124
      (Operacion.fila (fun _=>m+1) 0 (Sem.banco4 ⟨0,e,p,0,0⟩)) h := by
    rw [bancoFinal,filaUniforme]
    exact ⟨h,old⟩
  obtain ⟨h,seq⟩ := antepone tr (m+1) bcap (show 213<226 by decide) fin
  obtain ⟨ns,ss,an,inp,ib,bar,sur⟩ := Inicio.uniformeFisica (entrada e p) m cap
  rw [bancoInicio] at sur
  have sec : Rectangulo.Filas w 124 ss h := by rw [sur]; exact seq
  have total : Rectangulo.Filas w 0 ns (h+1) := .paso an bar sec
  obtain ⟨j,indices,raster⟩ := Rectangulo.indices ancho total
  let f := fun i : Nat => ns[i]?.getD 0
  have bits (i : Nat) (iw : i<w) : f i≤1 := by
    have hi : i<ns.length := by rw [an]; exact iw
    simpa only [f,List.getElem?_eq_getElem hi,Option.getD_some] using ib ns[i] (List.getElem_mem ..)
  have dto : entrada e p=pack 2 w f := by
    rw [packListaInd,an] at inp
    exact inp.symm
  have lg : m+2≤w-1 := by dsimp [w]; omega
  obtain ⟨K,s,rn,eq⟩ := anteponeFila indices raster bits
  exact ⟨w,K,s,rn,dto.trans (extPack _ _ _ _ (fun i hi=>(eq i hi).symm)),
    Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) lg)⟩

theorem completoGlobal {e p : Nat} (he : 0<e) (hp : 0<p) (em : H11.Fuente.Emite e p) :
    ∃ w N, ∃ j : Nat → Nat, Raster0 w N j ∧ w<N ∧ entrada e p=pack 2 w j ∧
      entrada e p<2^(w-1) := by
  obtain ⟨w,K,j,r,dat,cota⟩ := completoSemilla he hp em
  have h := dosFilas r
  have hw := r.ancho
  exact ⟨w,w+K,j,r,by omega,dat,cota⟩

end H23.Semilla
