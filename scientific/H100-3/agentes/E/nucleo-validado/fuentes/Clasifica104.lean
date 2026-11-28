import Campos104
import Preludio104

namespace H22.Pistas.Literal
open H2.FichasE
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def levanta (t : Ficha) : Ficha :=
  ⟨if t.oeste=0 then 124 else t.oeste,
   if t.este=0 ∧ t.sur≠0 then 124 else t.este,
   if t.norte=0 then 0 else t.norte+2, if t.sur=0 then 0 else t.sur+2⟩

inductive Op where
  | inc (r next : Nat)
  | dec (r cero next : Nat)
deriving DecidableEq, Inhabited

def pre : List Op :=
  [.inc 2 214,.dec 2 217 215,.dec 0 222 216,.inc 3 214,
   .inc 1 218,.dec 3 220 219,.inc 2 218,.inc 2 221,
   .inc 2 214,.dec 2 223 222,.dec 3 0 224,.inc 0 225,.dec 1 212 223]

def ramas : Op → List (Nat × Nat × Nat)
  | .inc r j => [(0,r,j)]
  | .dec r a b => [(2,r,a),(1,r,b)]

def cabezas : List Ficha := (List.range pre.length).flatMap fun p =>
  (ramas pre[p]!).flatMap fun (m,r,dst) =>
    [0,1].flatMap fun b =>
      ((H2.FichasE.comienzo m r dst b).map fun (e,s) =>
        levanta ⟨0,e,5+2*(213+p)+b,s⟩)

def desde (k : Nat) : List Ficha :=
  (if k=0 then [0,1] else [0]).flatMap (fun b =>
      [⟨125+k,125+k,b,3+b⟩] ++ (if k=39 then [⟨125+k,124,b,3+b⟩] else [])) ++
    (if k<39 then [⟨125+k,126+k,0,5⟩] ++
      (if k=38 then [⟨125+k,124,0,5⟩] else []) else [])
def arranque : List Ficha :=
  [⟨0,125,0,433⟩,⟨0,125,1,434⟩] ++ (List.range 40).flatMap desde
def admitidas := H2.FichasE.literal.map levanta ++ cabezas ++ arranque

theorem identidad : H22.Pistas.Campos.tabla = H2.FichasE.ordena admitidas := by rfl
theorem corresponde (t : Ficha) : t ∈ H22.Pistas.Campos.tabla ↔
    (∃ s ∈ H2.FichasE.literal,levanta s=t) ∨ t∈cabezas ∨ t∈arranque := by
  rw [identidad,ordena,radix_mem]
  simp only [admitidas,List.mem_append,List.mem_map,or_assoc]

#print axioms identidad
#print axioms corresponde
end H22.Pistas.Literal
