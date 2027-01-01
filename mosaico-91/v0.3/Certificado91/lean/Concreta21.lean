import Dispersa21
import Universal21
namespace E21.Concreta
open E18.Cinta E17.Fichas E21.Tabla E21.Universal

abbrev SP := E20.Par.S PC
abbrev SC := E19.Carga.Estado SP
abbrev ST := E19.Barrido.Fase SC
abbrev GT := Option (E19.Contadores.Celda R)

def baseP : List SP :=
 [.start,.start1,.start2,.start3,.sq,.sqx,.sqx1,.sqback,.sqbackx,.sqagain,.sqnext,.sqnextx,.sqnextx1,.sqnextback,.sqnextbackx,.plus,.mul1,.mul1x,.mul1x1,.mul1back,.mul1backx,.mul1again,.mul1next,.mul1nextx,.mul1nextx1,.mul1nextback,.mul1nextbackx,.mul2,.mul2x,.mul2x1,.mul2back,.mul2backx,.mul2again,.mul2next,.mul2nextx,.mul2nextx1,.mul2nextback,.mul2nextbackx,.wipe,.cmp,.last,.test,.save,.recover,.excess,.restore,.restorex,.done,.doneB,.doneQ,.next,.branch,.carry,.carry1,.update,.updatex,.updatex1,.updateback,.updatebackx,.updateagain,.updatenext,.updatenextx,.updatenextx1,.updatenextback,.updatenextbackx,.dropB,.dropQ,.change,.changex,.reset,.resetQ,.transfer,.transferx,.restart,.restart1,.restart2,.restart3] ++
 (List.finRange 213).map E20.Par.S.run

def baseC : List SC :=
  [.inicia,.lee,.baja false,.baja true,.suma,.dup false,.dup true,.dup2 false,.dup2 true,
    .pasa,.sube,.limpia] ++ baseP.map E19.Carga.Estado.corre

def ss : List ST :=
  baseC.map E19.Barrido.Fase.busca ++ baseC.map E19.Barrido.Fase.vuelve

def registros : List R :=
  [.v,.peso,.tmp,.aux .b,.aux .q,.aux .a,.aux .d,.aux .t,.aux .u] ++
  (List.finRange 38).map (fun j => .aux (.otro j))

def gs : List GT :=
  [none,some .hueco,some (.dato false),some (.dato true)] ++
  registros.map (fun r => some (.marca r))

set_option maxHeartbeats 1800000 in
theorem todosP (s : SP) : s∈baseP := by
  unfold baseP
  cases s with
  | run i => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,by simp,rfl⟩))
  | _ => exact List.mem_append.mpr (.inl (by decide))

theorem todosC (s : SC) : s∈baseC := by
  cases s with
  | baja b | dup b | dup2 b => cases b <;> simp [baseC]
  | _ => simp [baseC,todosP]

theorem todosS (s : ST) : s∈ss := by
  cases s <;> simp [ss,todosC]

theorem todosR (r : R) : r∈registros := by
  cases r with
  | aux auxil => cases auxil <;> simp [registros]
  | _ => simp [registros]

theorem todosG (g : GT) : g∈gs := by
  cases g with
  | none => simp [gs]
  | some c =>
    cases c with
    | dato b => cases b <;> simp [gs]
    | _ => simp [gs,todosR]

set_option maxRecDepth 8192 in
theorem tam : ss.length=604 ∧ gs.length=51 := by
  simp only [ss,gs,baseP,baseC,registros,List.length_append,List.length_map,List.length_finRange]
  decide

abbrev M : Motor ST GT := E19.Carga.motor universal
def fichas := E21.Dispersa.lista M ss gs

theorem exacta (o e : H (K ST)) (n u : V (C ST GT)) :
    (o,n,e,u)∈fichas ↔ Regla (tabla M) o n e u :=
  E21.Dispersa.fiel M todosS todosG o e n u

#print axioms todosP
#print axioms todosS
#print axioms todosG
#print axioms tam
#print axioms exacta
#eval fichas.length
end E21.Concreta
