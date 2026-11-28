import Interprete
import Trayectoria

namespace H12.Aristas
open H11.Trayectoria (Arista)
open H11.Balance (Op)
open H100.Interprete (Instr Estado Banco Paso Llega programa pon)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

deriving instance DecidableEq for Op
deriving instance DecidableEq for Arista

def ids : List Nat := List.range 315

def porFila (k : Nat) : List Arista :=
  match programa k with
  | some (.inc r j) => [⟨k,j,.inc r⟩]
  | some (.dec r z j) => [⟨k,z,.cero r⟩,⟨k,j,.dec r⟩]
  | some (.salta j) => [⟨k,j,.salto⟩]
  | _ => []

private def reserva : Arista := ⟨0,0,.salto⟩

def arista (k : Nat) : Arista :=
  match k / 16 with
  | 0 => ((#[⟨0,1,.inc 2⟩,⟨1,5,.cero 0⟩,⟨1,2,.dec 0⟩,⟨2,4,.cero 0⟩,
      ⟨2,3,.dec 0⟩,⟨3,1,.inc 3⟩,⟨4,5,.inc 4⟩,⟨5,7,.cero 3⟩,
      ⟨5,6,.dec 3⟩,⟨6,5,.inc 0⟩,⟨7,16,.cero 0⟩,⟨7,8,.dec 0⟩,
      ⟨8,9,.inc 0⟩,⟨9,12,.cero 2⟩,⟨9,10,.dec 2⟩,⟨10,11,.inc 5⟩] : Array Arista)[k%16]?).getD reserva
  | 1 => ((#[⟨11,9,.inc 5⟩,⟨12,14,.cero 5⟩,⟨12,13,.dec 5⟩,⟨13,12,.inc 2⟩,
      ⟨14,1,.cero 4⟩,⟨14,15,.dec 4⟩,⟨15,1,.inc 2⟩,⟨16,17,.cero 4⟩,
      ⟨16,16,.dec 4⟩,⟨17,19,.cero 2⟩,⟨17,18,.dec 2⟩,⟨18,17,.inc 6⟩,
      ⟨19,122,.inc 7⟩,⟨20,22,.cero 8⟩,⟨20,21,.dec 8⟩,⟨21,20,.inc 9⟩] : Array Arista)[k%16]?).getD reserva
  | 2 => ((#[⟨22,212,.cero 9⟩,⟨22,23,.dec 9⟩,⟨23,24,.inc 9⟩,⟨24,26,.cero 6⟩,
      ⟨24,25,.dec 6⟩,⟨25,24,.inc 10⟩,⟨26,27,.inc 11⟩,⟨27,30,.cero 10⟩,
      ⟨27,28,.dec 10⟩,⟨28,29,.inc 6⟩,⟨29,27,.inc 12⟩,⟨30,32,.cero 12⟩,
      ⟨30,31,.dec 12⟩,⟨31,30,.inc 10⟩,⟨32,35,.cero 9⟩,⟨32,33,.dec 9⟩] : Array Arista)[k%16]?).getD reserva
  | 3 => ((#[⟨33,34,.inc 13⟩,⟨34,32,.inc 12⟩,⟨35,37,.cero 12⟩,⟨35,36,.dec 12⟩,
      ⟨36,35,.inc 9⟩,⟨37,82,.cero 13⟩,⟨37,38,.dec 13⟩,⟨38,39,.cero 14⟩,
      ⟨38,38,.dec 14⟩,⟨39,40,.cero 15⟩,⟨39,39,.dec 15⟩,⟨40,41,.cero 16⟩,
      ⟨40,40,.dec 16⟩,⟨41,42,.cero 17⟩,⟨41,41,.dec 17⟩,⟨42,122,.inc 18⟩] : Array Arista)[k%16]?).getD reserva
  | 4 => ((#[⟨43,66,.cero 8⟩,⟨43,44,.dec 8⟩,⟨44,47,.cero 8⟩,⟨44,45,.dec 8⟩,
      ⟨45,48,.cero 8⟩,⟨45,46,.dec 8⟩,⟨46,51,.cero 8⟩,⟨46,212,.dec 8⟩,
      ⟨47,54,.inc 14⟩,⟨48,49,.inc 19⟩,⟨49,50,.inc 14⟩,⟨50,54,.inc 14⟩,
      ⟨51,52,.inc 14⟩,⟨52,53,.inc 14⟩,⟨53,54,.inc 14⟩,⟨54,122,.inc 20⟩] : Array Arista)[k%16]?).getD reserva
  | 5 => ((#[⟨55,57,.cero 8⟩,⟨55,56,.dec 8⟩,⟨56,55,.inc 15⟩,⟨57,122,.inc 21⟩,
      ⟨58,138,.inc 22⟩,⟨59,61,.cero 8⟩,⟨59,60,.dec 8⟩,⟨60,59,.inc 16⟩,
      ⟨61,66,.cero 19⟩,⟨61,62,.dec 19⟩,⟨62,122,.inc 23⟩,⟨63,138,.inc 24⟩,
      ⟨64,66,.cero 8⟩,⟨64,65,.dec 8⟩,⟨65,64,.inc 17⟩,⟨66,37,.cero 11⟩] : Array Arista)[k%16]?).getD reserva
  | 6 => ((#[⟨66,67,.dec 11⟩,⟨67,69,.cero 11⟩,⟨67,68,.dec 11⟩,⟨68,37,.inc 11⟩,
      ⟨69,70,.cero 25⟩,⟨69,69,.dec 25⟩,⟨70,72,.cero 14⟩,⟨70,71,.dec 14⟩,
      ⟨71,70,.inc 25⟩,⟨72,73,.cero 26⟩,⟨72,72,.dec 26⟩,⟨73,75,.cero 15⟩,
      ⟨73,74,.dec 15⟩,⟨74,73,.inc 26⟩,⟨75,76,.cero 27⟩,⟨75,75,.dec 27⟩] : Array Arista)[k%16]?).getD reserva
  | 7 => ((#[⟨76,78,.cero 16⟩,⟨76,77,.dec 16⟩,⟨77,76,.inc 27⟩,⟨78,79,.cero 28⟩,
      ⟨78,78,.dec 28⟩,⟨79,81,.cero 17⟩,⟨79,80,.dec 17⟩,⟨80,79,.inc 28⟩,
      ⟨81,37,.salto⟩,⟨82,212,.cero 6⟩,⟨82,83,.dec 6⟩,⟨83,84,.cero 6⟩,
      ⟨83,212,.dec 6⟩,⟨84,212,.cero 25⟩,⟨84,85,.dec 25⟩,⟨85,89,.cero 26⟩] : Array Arista)[k%16]?).getD reserva
  | 8 => ((#[⟨85,86,.dec 26⟩,⟨86,171,.inc 29⟩,⟨87,184,.inc 30⟩,⟨88,85,.salto⟩,
      ⟨89,171,.inc 31⟩,⟨90,108,.cero 25⟩,⟨90,91,.dec 25⟩,⟨91,109,.cero 25⟩,
      ⟨91,92,.dec 25⟩,⟨92,95,.cero 32⟩,⟨92,93,.dec 32⟩,⟨93,94,.inc 33⟩,
      ⟨94,92,.inc 12⟩,⟨95,97,.cero 12⟩,⟨95,96,.dec 12⟩,⟨96,95,.inc 32⟩] : Array Arista)[k%16]?).getD reserva
  | 9 => ((#[⟨97,100,.cero 1⟩,⟨97,98,.dec 1⟩,⟨98,99,.inc 34⟩,⟨99,97,.inc 12⟩,
      ⟨100,102,.cero 12⟩,⟨100,101,.dec 12⟩,⟨101,100,.inc 1⟩,⟨102,104,.cero 33⟩,
      ⟨102,103,.dec 33⟩,⟨103,105,.cero 34⟩,⟨103,102,.dec 34⟩,⟨104,211,.cero 34⟩,
      ⟨104,105,.dec 34⟩,⟨105,106,.cero 33⟩,⟨105,105,.dec 33⟩,⟨106,107,.cero 34⟩] : Array Arista)[k%16]?).getD reserva
  | 10 => ((#[⟨106,106,.dec 34⟩,⟨107,113,.salto⟩,⟨108,113,.inc 32⟩,⟨109,113,.cero 32⟩,
      ⟨109,110,.dec 32⟩,⟨110,112,.cero 28⟩,⟨110,111,.dec 28⟩,⟨111,110,.inc 11⟩,
      ⟨112,115,.salto⟩,⟨113,115,.cero 27⟩,⟨113,114,.dec 27⟩,⟨114,113,.inc 11⟩,
      ⟨115,116,.inc 11⟩,⟨116,155,.inc 35⟩,⟨117,27,.cero 36⟩,⟨117,118,.dec 36⟩] : Array Arista)[k%16]?).getD reserva
  | 11 => ((#[⟨118,119,.inc 36⟩,⟨119,199,.inc 37⟩,⟨120,155,.inc 38⟩,⟨121,117,.salto⟩,
      ⟨122,126,.cero 6⟩,⟨122,123,.dec 6⟩,⟨123,125,.cero 6⟩,⟨123,124,.dec 6⟩,
      ⟨124,122,.inc 3⟩,⟨125,126,.inc 4⟩,⟨126,128,.cero 3⟩,⟨126,127,.dec 3⟩,
      ⟨127,126,.inc 6⟩,⟨128,212,.cero 6⟩,⟨128,129,.dec 6⟩,⟨129,130,.inc 6⟩] : Array Arista)[k%16]?).getD reserva
  | 12 => ((#[⟨130,132,.cero 4⟩,⟨130,131,.dec 4⟩,⟨131,122,.inc 8⟩,⟨132,133,.cero 7⟩,
      ⟨132,20,.dec 7⟩,⟨133,134,.cero 18⟩,⟨133,43,.dec 18⟩,⟨134,135,.cero 20⟩,
      ⟨134,55,.dec 20⟩,⟨135,136,.cero 21⟩,⟨135,58,.dec 21⟩,⟨136,137,.cero 23⟩,
      ⟨136,63,.dec 23⟩,⟨137,212,.salto⟩,⟨138,141,.cero 8⟩,⟨138,139,.dec 8⟩] : Array Arista)[k%16]?).getD reserva
  | 13 => ((#[⟨139,140,.inc 33⟩,⟨140,138,.inc 12⟩,⟨141,143,.cero 12⟩,⟨141,142,.dec 12⟩,
      ⟨142,141,.inc 8⟩,⟨143,146,.cero 9⟩,⟨143,144,.dec 9⟩,⟨144,145,.inc 34⟩,
      ⟨145,143,.inc 12⟩,⟨146,148,.cero 12⟩,⟨146,147,.dec 12⟩,⟨147,146,.inc 9⟩,
      ⟨148,150,.cero 33⟩,⟨148,149,.dec 33⟩,⟨149,212,.cero 34⟩,⟨149,148,.dec 34⟩] : Array Arista)[k%16]?).getD reserva
  | 14 => ((#[⟨150,212,.cero 34⟩,⟨150,151,.dec 34⟩,⟨151,152,.cero 34⟩,⟨151,151,.dec 34⟩,
      ⟨152,153,.cero 22⟩,⟨152,59,.dec 22⟩,⟨153,154,.cero 24⟩,⟨153,64,.dec 24⟩,
      ⟨154,212,.salto⟩,⟨155,158,.cero 39⟩,⟨155,156,.dec 39⟩,⟨156,157,.inc 5⟩,
      ⟨157,155,.inc 5⟩,⟨158,160,.cero 5⟩,⟨158,159,.dec 5⟩,⟨159,158,.inc 39⟩] : Array Arista)[k%16]?).getD reserva
  | 15 => ((#[⟨160,161,.inc 39⟩,⟨161,168,.cero 32⟩,⟨161,162,.dec 32⟩,⟨162,165,.cero 39⟩,
      ⟨162,163,.dec 39⟩,⟨163,164,.inc 5⟩,⟨164,162,.inc 5⟩,⟨165,167,.cero 5⟩,
      ⟨165,166,.dec 5⟩,⟨166,165,.inc 39⟩,⟨167,161,.salto⟩,⟨168,169,.cero 35⟩,
      ⟨168,117,.dec 35⟩,⟨169,170,.cero 38⟩,⟨169,121,.dec 38⟩,⟨170,212,.salto⟩] : Array Arista)[k%16]?).getD reserva
  | 16 => ((#[⟨171,181,.cero 39⟩,⟨171,172,.dec 39⟩,⟨172,173,.inc 39⟩,⟨173,177,.cero 39⟩,
      ⟨173,174,.dec 39⟩,⟨174,176,.cero 39⟩,⟨174,175,.dec 39⟩,⟨175,173,.inc 3⟩,
      ⟨176,177,.inc 4⟩,⟨177,179,.cero 3⟩,⟨177,178,.dec 3⟩,⟨178,177,.inc 39⟩,
      ⟨179,180,.cero 4⟩,⟨179,181,.dec 4⟩,⟨180,173,.inc 32⟩,⟨181,182,.cero 29⟩] : Array Arista)[k%16]?).getD reserva
  | 17 => ((#[⟨181,87,.dec 29⟩,⟨182,183,.cero 31⟩,⟨182,90,.dec 31⟩,⟨183,212,.salto⟩,
      ⟨184,187,.cero 36⟩,⟨184,185,.dec 36⟩,⟨185,186,.inc 5⟩,⟨186,184,.inc 5⟩,
      ⟨187,189,.cero 5⟩,⟨187,188,.dec 5⟩,⟨188,187,.inc 36⟩,⟨189,190,.inc 36⟩,
      ⟨190,197,.cero 32⟩,⟨190,191,.dec 32⟩,⟨191,194,.cero 36⟩,⟨191,192,.dec 36⟩] : Array Arista)[k%16]?).getD reserva
  | 18 => ((#[⟨192,193,.inc 5⟩,⟨193,191,.inc 5⟩,⟨194,196,.cero 5⟩,⟨194,195,.dec 5⟩,
      ⟨195,194,.inc 36⟩,⟨196,190,.salto⟩,⟨197,198,.cero 30⟩,⟨197,88,.dec 30⟩,
      ⟨198,212,.salto⟩,⟨199,209,.cero 36⟩,⟨199,200,.dec 36⟩,⟨200,201,.inc 36⟩,
      ⟨201,205,.cero 36⟩,⟨201,202,.dec 36⟩,⟨202,204,.cero 36⟩,⟨202,203,.dec 36⟩] : Array Arista)[k%16]?).getD reserva
  | 19 => ((#[⟨203,201,.inc 3⟩,⟨204,205,.inc 4⟩,⟨205,207,.cero 3⟩,⟨205,206,.dec 3⟩,
      ⟨206,205,.inc 36⟩,⟨207,208,.cero 4⟩,⟨207,209,.dec 4⟩,⟨208,201,.inc 32⟩,
      ⟨209,210,.cero 37⟩,⟨209,120,.dec 37⟩,⟨210,212,.salto⟩] : Array Arista)[k%16]?).getD reserva
  | _ => reserva

def inicial (e p : Nat) : Banco := fun r => if r=0 then e else if r=1 then p else 0

theorem tablaLiteral : ids.map arista = (List.range 213).flatMap porFila := by decide

def acotada (a : Arista) : Bool :=
  decide (a.origen < 213 ∧ a.destino < 213) &&
    (match a.op with | .salto => true | .inc r | .dec r | .cero r => decide (r<40))

theorem cotasTabla : (ids.map arista).all acotada = true := by decide

theorem miembroTabla {k : Nat} (hk : k ∈ ids) :
    arista k ∈ porFila (arista k).origen := by
  have hm : arista k ∈ ids.map arista := List.mem_map.mpr ⟨k,hk,rfl⟩
  rw [tablaLiteral] at hm
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
  have origen {a : Arista} (ha : a ∈ porFila j) : a.origen=j := by
    unfold porFila at ha
    split at ha <;> simp_all <;> grind
  exact origen hj ▸ hj

theorem idParaFila {k : Nat} (hk : k<213) {a : Arista} (ha : a ∈ porFila k) :
    ∃ j ∈ ids, arista j = a := by
  apply List.mem_map.mp
  rw [tablaLiteral]
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,ha⟩

theorem limiteDestino {j : Nat} (hj : j∈ids) : (arista j).destino<213 := by
  have h := List.all_eq_true.mp cotasTabla (arista j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  simp only [acotada,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

def activa (a : Arista) (s t : Estado) : Prop :=
  a.origen=s.pc ∧ a.destino=t.pc ∧ H11.Balance.paso a.op s.reg t.reg

private theorem sube (b : Banco) (i : Nat) :
    pon b i (b i+1) = fun r => if r=i then b r+1 else b r := by
  funext r
  by_cases h : r=i <;> simp [pon,h]

private theorem baja (b : Banco) (i : Nat) :
    pon b i (b i-1) = fun r => if r=i then b r-1 else b r := by
  funext r
  by_cases h : r=i <;> simp [pon,h]

theorem pasaFila (s t : Estado) :
    Paso s t ↔ ∃ a ∈ porFila s.pc, activa a s t := by
  constructor
  · intro h
    cases h with
    | @inc k b i j hi =>
      exact ⟨⟨k,j,.inc i⟩,by simp [porFila,hi],rfl,rfl,sube b i⟩
    | @cero k b i z j hi hz =>
      exact ⟨⟨k,z,.cero i⟩,by simp [porFila,hi],rfl,rfl,hz,rfl⟩
    | @pos k b i z j v hi hv =>
      refine ⟨⟨k,j,.dec i⟩,by simp [porFila,hi],rfl,rfl,show 0<b i by omega,?_⟩
      have e : v=b i-1 := by omega
      rw [e]; exact baja b i
    | @salta k b j hi => exact ⟨⟨k,j,.salto⟩,by simp [porFila,hi],rfl,rfl,rfl⟩
  · rcases s with ⟨k,b⟩
    rcases t with ⟨j,c⟩
    rintro ⟨a,ha,hor,hd,hp⟩
    simp only at ha hor hd hp
    cases hi : programa k with
    | none => simp [porFila,hi] at ha
    | some ins =>
      cases ins with
      | acepta | rechaza => simp [porFila,hi] at ha
      | inc i dst =>
        simp [porFila,hi] at ha
        subst a
        change dst=j at hd; subst j
        change c = _ at hp
        rw [←sube] at hp; subst c
        exact Paso.inc hi
      | dec i z dst =>
        simp [porFila,hi] at ha
        rcases ha with rfl | rfl
        · change z=j at hd; subst j
          obtain ⟨hz,rfl⟩ := hp
          exact Paso.cero hi hz
        · change dst=j at hd; subst j
          obtain ⟨hz,hb⟩ := hp
          rw [←baja] at hb; subst c
          exact Paso.pos hi (by omega)
      | salta dst =>
        simp [porFila,hi] at ha
        subst a
        change dst=j at hd; subst j
        change c=b at hp; subst c
        exact Paso.salta hi

theorem pasoLiteral (s t : Estado) (hs : s.pc<213) :
    Paso s t ↔ ∃ j ∈ ids, activa (arista j) s t := by
  rw [pasaFila]
  constructor
  · rintro ⟨a,ha,act⟩
    obtain ⟨j,hj,rfl⟩ := idParaFila hs ha
    exact ⟨j,hj,act⟩
  · rintro ⟨j,hj,act⟩
    exact ⟨arista j,act.1 ▸ miembroTabla hj,act⟩

#print axioms tablaLiteral
#print axioms pasoLiteral
end H12.Aristas
