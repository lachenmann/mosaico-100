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
import Puente23
import Puerto102

namespace H23.Fisico100
open H23.Mosaico H23.Mosaico.Constantes H23.Puerto H11.Bloques H100.H22B

private theorem umbral4 : 4≤umbral := by decide
private theorem cotaK : K<umbral := by decide
attribute [local irreducible] umbral K

theorem separacion {e p : Nat} {x : Datos} (co : Exterior e p x) {j : Nat} (hj : x.J=2^j) :
    x.L &&& x.P=0 ↔ x.X &&& x.Xb=0 ∧ (2*x.c) &&& x.Gw=0 ∧ x.A &&& x.mascara=0 := by
  obtain ⟨_,pw,pj,_,_,_,pu,_,_,_,_,pib,px,pxb,_,_⟩ := co.pos
  have hr : 4≤x.R := co.radio ▸ Nat.le_trans umbral4 (Nat.le_add_right ..)
  have hm : K<x.R := co.radio ▸ Nat.lt_of_lt_of_le cotaK (Nat.le_add_right ..)
  have rbound := Nat.mul_le_mul_right x.G (show K≤x.R-1 by omega)
  rw [Nat.mul_comm (x.R-1) x.G,co.geoJ] at rbound
  have s := co.sumaX
  have xx : x.X<x.J := by omega
  have xb : x.Xb<x.J := by omega
  have wJ := Nat.le_mul_of_pos_right x.W pu
  rw [←co.altura] at wJ
  have wg := Nat.le_mul_of_pos_right x.Gw (show 0<x.R-1 by omega)
  rw [co.geoW] at wg
  have gd : x.Gw<x.J := by omega
  have eq := co.datos
  have is := co.sumaI
  have cc := Nat.mul_le_mul_right x.c (show 2≤x.R-2 by omega)
  have bd : 2*x.c<x.J := by omega
  rw [hj] at xx xb bd gd
  simp only [Datos.L,Datos.P,hj,separa j _ _ _ _ gd bd,separa j _ _ _ _ xx xb]
  rw [Nat.and_comm x.Gw (2*x.c)]
  exact ⟨fun ⟨a,b,c⟩=>⟨b,a,c⟩,fun ⟨b,a,c⟩=>⟨a,b,c⟩⟩

theorem puerto {e p : Nat} {x : Datos} (co : Exterior e p x) :
    (∃ d : Datos29, Pos29 d ∧ Eqs102 (x.L:Int) ((x.L:Int)+2*(x.P:Int)) x.J d) ↔
    x.L &&& x.P=0 ∧ ∃ j,x.J=2^j := by
  obtain ⟨_,pw,_,_,_,pt,pu,pgw,_,_,_,_,px,_,_,_⟩ := co.pos
  have hr : 4≤x.R := co.radio ▸ Nat.le_trans umbral4 (Nat.le_add_right ..)
  obtain ⟨hj,lim,tam⟩ := Puente.limites (Gw:=x.Gw) hr pt pu co.palabra co.altura
    (Nat.add_pos_left px (x.J*x.A))
  change x.J≤x.L at lim
  change 3≤x.L at tam
  have cambio : x.L-1+1=x.L := by omega
  have im : (((x.L-1)+2*x.P+1:Nat):Int)=(x.L:Int)+2*(x.P:Int) := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,Int.natCast_sub (by omega : 1≤x.L),
      show ((2:Nat):Int)=2 by decide]
    omega
  have puente (d : Datos29) : Literal102 (x.L-1) x.P x.J d ↔
      Pos29 d ∧ Eqs102 (x.L:Int) ((x.L:Int)+2*(x.P:Int)) x.J d := by
    unfold Literal102
    rw [cambio,im]
  apply Puente.puerto (hi:=x.X+x.J*x.A) (lo:=x.Xb+x.J*x.mascara) hr pw co.palabra co.altura co.geoW rfl rfl tam
  · rintro ⟨d,h⟩
    obtain ⟨b,j,k⟩ := reflejado_sonido (x.L-1) x.P (x.J:Int) (by omega) (by omega)
      (by rw [cambio];exact_mod_cast lim) ⟨d,(puente d).mpr h⟩
    exact ⟨b,j,by exact_mod_cast k⟩
  · rintro ha hb bits ⟨j,k⟩
    obtain ⟨d,h⟩ := reflejado_completo (x.L-1) x.P (x.J:Int) ha hb (by omega)
      (by rw [cambio];exact_mod_cast lim) ⟨bits,j,by exact_mod_cast k⟩
    exact ⟨d,(puente d).mp h⟩

end H23.Fisico100
