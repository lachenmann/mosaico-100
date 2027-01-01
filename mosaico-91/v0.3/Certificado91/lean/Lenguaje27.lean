import Std
/- Extractos de Enunciado21 y AM92Literal. GPL-3.0-only.
   Se mantienen las definiciones del lenguaje de la etapa 01. -/
namespace H21.Enunciado
abbrev Positivo := {n : Nat // 0<n}
end H21.Enunciado
namespace M92.AM
structure FilaA where
  suma : Bool
  a : Nat
  b : Nat
  c : Nat

def cumpleA (v : Nat → Int) (r : FilaA) : Prop :=
  if r.suma then v r.a+v r.b=v r.c else v r.a*v r.b=v r.c

def cumpleListaA (v : Nat → Int) : List FilaA → Prop
  | [] => True
  | r::rs => cumpleA v r ∧ cumpleListaA v rs

end M92.AM
