import Std

namespace H11.Fuente

-- Semántica externa independiente de las 213 filas del intérprete.
inductive Instruccion where
  | halt
  | inc (r j : Nat)
  | dec (r z p : Nat)
  | out (r j : Nat)
  deriving DecidableEq, Repr

def campo : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::bs => some (0,bs)
  | true::bs => do
    let (n,tail) ← campo bs
    pure (n+1,tail)

def instruccion (n : Nat) (bs : List Bool) : Option (Instruccion × List Bool) := do
  let (op,tail) ← campo bs
  match op with
  | 0 => pure (.halt,tail)
  | 1 | 2 | 3 =>
    let (r,tail) ← campo tail
    let (j,tail) ← campo tail
    guard (j<n)
    if op=2 then
      let (v,tail) ← campo tail
      guard (v<n)
      pure (.dec r j v,tail)
    else if op=1 then pure (.inc r j,tail)
    else pure (.out r j,tail)
  | _ => none

def lista (n : Nat) : Nat → List Bool → Option (List Instruccion)
  | 0, [] => some []
  | 0, _::_ => none
  | k+1, bs => do
    let (op,tail) ← instruccion n bs
    pure (op::(← lista n k tail))

def decodifica (e : Nat) : Option (List Instruccion) := do
  guard (0<e)
  let bs := (List.range (Nat.log2 e)).reverse.map e.testBit
  let (n,tail) ← campo bs
  guard (0<n)
  lista n n tail

structure Config where
  pc : Nat
  r : Nat → Nat

def inicial : Config := ⟨0,fun _ => 0⟩
def actualiza (f : Nat → Nat) (j v : Nat) := fun r => if r=j then v else f r

def paso (programa : List Instruccion) (s : Config) : Option (Config × Option Nat) := do
  match ← programa[s.pc]? with
  | .halt => none
  | .inc r j => pure (⟨j,actualiza s.r r (s.r r+1)⟩,none)
  | .dec r z p =>
    if s.r r=0 then pure (⟨z,s.r⟩,none)
    else pure (⟨p,actualiza s.r r (s.r r-1)⟩,none)
  | .out r j => pure (⟨j,s.r⟩,if s.r r=0 then none else some (s.r r))

inductive Alcanza (programa : List Instruccion) : Config → Prop where
  | inicio : Alcanza programa inicial
  | sigue {s t evt} : Alcanza programa s → paso programa s=some (t,evt) → Alcanza programa t

def Emite (e p : Nat) : Prop := ∃ programa s t,
  decodifica e=some programa ∧ Alcanza programa s ∧ paso programa s=some (t,some p)

theorem pasoPositivo {prog : List Instruccion} {s t : Config} {p : Nat}
    (h : paso prog s=some (t,some p)) : 0<p := by
  unfold paso at h
  cases op : prog[s.pc]? with
  | none => simp [op] at h
  | some i =>
    cases i with
    | halt => simp [op] at h
    | inc r j => simp [op] at h
    | dec r z p =>
      by_cases hz : s.r r=0 <;> simp [op,hz] at h
    | out r j =>
      by_cases hz : s.r r=0 <;> simp [op,hz] at h
      omega

theorem emisionPositiva {e p : Nat} (h : Emite e p) : 0<p := by
  obtain ⟨_,_,_,_,_,h⟩ := h
  exact pasoPositivo h

theorem invalidoSilencioso (e p : Nat) (h : decodifica e=none) : ¬ Emite e p := by
  rintro ⟨_,_,_,v,_,_⟩
  simp [h] at v

theorem entradaReal : decodifica 29880=some [.inc 0 1,.out 0 0] := by decide

theorem ejemplo : Emite 29880 1 := by
  let p : List Instruccion := [.inc 0 1,.out 0 0]
  let f := actualiza inicial.r 0 1
  let s : Config := ⟨1,f⟩
  exact ⟨p,s,⟨0,f⟩,entradaReal,Alcanza.sigue Alcanza.inicio (show paso p inicial=some (s,none) from rfl),rfl⟩

#print axioms ejemplo
#print axioms invalidoSilencioso
#print axioms emisionPositiva
end H11.Fuente
