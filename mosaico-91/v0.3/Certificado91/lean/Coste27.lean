import Sistema
import Cambio27
namespace E27.Formal
open H21.Enunciado M92.AM FJ10.Resultado
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Constantes
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
def filas : List FilaA := [
  ⟨true,110,5,2⟩, -- A001
  ⟨false,1,1,41⟩, -- A002
  ⟨false,0,41,42⟩, -- A004
  ⟨true,42,6,2⟩, -- A005
  ⟨false,2,7,3⟩, -- A006
  ⟨false,3,8,4⟩, -- A007
  ⟨false,9,2,43⟩, -- A008
  ⟨true,43,106,44⟩, -- A009
  ⟨true,9,4,44⟩, -- A010
  ⟨true,107,45,2⟩, -- A011
  ⟨false,45,10,46⟩, -- A012
  ⟨true,13,42,47⟩, -- A013
  ⟨true,10,11,7⟩, -- A014
  ⟨true,12,13,48⟩, -- A015
  ⟨false,111,9,48⟩, -- A016
  ⟨false,3,114,49⟩, -- A017
  ⟨false,2,113,50⟩, -- A018
  ⟨true,112,50,51⟩, -- A019
  ⟨true,51,49,52⟩, -- A020
  ⟨false,12,52,14⟩, -- A021
  ⟨false,5,44,53⟩, -- A022
  ⟨false,4,14,54⟩, -- A023
  ⟨true,54,9,55⟩, -- A024
  ⟨false,4,55,56⟩, -- A025
  ⟨true,56,12,57⟩, -- A026
  ⟨false,4,53,58⟩, -- A027
  ⟨true,58,10,59⟩, -- A028
  ⟨false,4,59,60⟩, -- A029
  ⟨true,60,13,61⟩, -- A030
  ⟨false,3,40,62⟩, -- A031
  ⟨true,62,46,47⟩, -- A032
  ⟨false,107,61,63⟩, -- A033
  ⟨true,57,63,64⟩, -- A034
  ⟨true,107,64,65⟩, -- A035
  ⟨false,64,65,66⟩, -- A036
  ⟨false,15,15,67⟩, -- A037
  ⟨false,16,16,68⟩, -- A038
  ⟨false,66,68,69⟩, -- A039
  ⟨false,4,17,70⟩, -- A040
  ⟨false,64,70,16⟩, -- A041
  ⟨true,106,69,67⟩, -- A042
  ⟨false,18,18,71⟩, -- A043
  ⟨false,19,19,72⟩, -- A044
  ⟨false,69,72,73⟩, -- A045
  ⟨true,106,73,71⟩, -- A046
  ⟨false,64,20,19⟩, -- A047
  ⟨true,15,19,74⟩, -- A048
  ⟨false,74,74,75⟩, -- A049
  ⟨true,106,76,75⟩, -- A050
  ⟨false,21,21,77⟩, -- A051
  ⟨false,22,22,78⟩, -- A052
  ⟨false,76,78,79⟩, -- A053
  ⟨true,106,79,77⟩, -- A054
  ⟨false,19,23,22⟩, -- A055
  ⟨false,24,24,80⟩, -- A056
  ⟨false,25,25,81⟩, -- A057
  ⟨false,76,81,82⟩, -- A058
  ⟨true,106,82,80⟩, -- A059
  ⟨true,106,83,74⟩, -- A060
  ⟨false,83,82,84⟩, -- A061
  ⟨true,107,85,84⟩, -- A062
  ⟨false,84,85,86⟩, -- A063
  ⟨false,26,26,87⟩, -- A064
  ⟨false,27,27,88⟩, -- A065
  ⟨false,86,88,89⟩, -- A066
  ⟨true,106,89,87⟩, -- A067
  ⟨false,78,28,25⟩, -- A068
  ⟨false,24,29,90⟩, -- A069
  ⟨true,90,22,27⟩, -- A070
  ⟨false,22,30,91⟩, -- A071
  ⟨true,64,91,27⟩, -- A072
  ⟨false,31,31,92⟩, -- A073
  ⟨false,32,32,93⟩, -- A074
  ⟨false,76,93,94⟩, -- A075
  ⟨true,106,94,92⟩, -- A076
  ⟨false,64,33,95⟩, -- A077
  ⟨true,57,95,32⟩, -- A078
  ⟨true,32,34,21⟩, -- A079
  ⟨true,15,96,19⟩, -- A080
  ⟨false,96,96,97⟩, -- A081
  ⟨true,97,98,76⟩, -- A082
  ⟨false,96,32,99⟩, -- A083
  ⟨true,99,100,31⟩, -- A084
  ⟨false,98,36,101⟩, -- A085
  ⟨false,4,35,102⟩, -- A086
  ⟨true,101,102,100⟩, -- A087
  ⟨false,109,37,103⟩, -- A088
  ⟨true,108,104,103⟩, -- A089
  ⟨false,104,102,105⟩, -- A090
  ⟨true,105,38,98⟩, -- A091
  ⟨true,38,39,102⟩ -- A092
  ]

def sistema (c : Clave) : Sistema :=
  ⟨104,[1,2,3,4,c.theta,c.K,c.U,c.E,c.S],filas⟩

variable {c : Clave}
theorem conteo (c : Clave) :
    (sistema c).n=104 ∧ (sistema c).constantes.length=9 ∧
    ((sistema c).filas.filter (fun r => r.suma)).length=38 ∧
    ((sistema c).filas.filter (fun r => !r.suma)).length=53 ∧
    (sistema c).coste=91 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem formato (f : Pos c) : (sistema c).correcto := by
  constructor
  · have ht : 0<c.theta := Nat.lt_of_lt_of_le (by decide) f.theta
    simp [sistema,ht,f.k,f.u,f.e,f.s]
  · rfl

def valorN (S : Sistema) (e p : Nat) (y : Fin S.n → Positivo) (i : Nat) : Nat :=
  if h₀ : i = 0 then e else if h₁ : i = 1 then p
  else if h : i < 2 + S.n then (y ⟨i-2, by omega⟩).val
  else if i < S.ancho then (S.constantes[i-(2+S.n)]?).getD 0 else 0

theorem correctoValor (S : Sistema) (e p : Nat) (y : Fin S.n → Positivo) (i : Nat) :
    S.valor e p y i = (valorN S e p y i : Int) := by
  unfold Sistema.valor valorN
  by_cases h0 : i=0
  · simp [h0]
  by_cases h1 : i=1
  · simp [h1]
  by_cases h : i<2+S.n
  · simp [h0,h1,h]
  by_cases g : i<S.ancho <;> simp [h0,h1,h,g]

def prueba (v : Nat → Nat) : List FilaA → Prop
  | [] => True
  | r::rs => (if r.suma then v r.a+v r.b=v r.c else v r.a*v r.b=v r.c) ∧ prueba v rs

theorem porNaturales (S : Sistema) (e p : Nat) (y : Fin S.n → Positivo) (l : List FilaA) :
    cumpleListaA (S.valor e p y) l ↔ prueba (valorN S e p y) l := by
  induction l with
  | nil => exact Iff.rfl
  | cons r rs ih =>
    by_cases h : r.suma=true <;>
      simp only [cumpleListaA,cumpleA,prueba,h,ih,correctoValor,
        ← Int.natCast_add,← Int.natCast_mul,Int.natCast_inj]

theorem natural (c : Clave) (e p : Nat) :
    (sistema c).admite e p ↔ ∃ y : Fin 104 → Positivo, prueba (valorN (sistema c) e p y) filas :=
  exists_congr fun y => porNaturales (sistema c) e p y filas

#print axioms conteo
#print axioms formato
#print axioms natural
end E27.Formal