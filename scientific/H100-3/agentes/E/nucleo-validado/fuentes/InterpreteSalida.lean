import Interprete
import InterpreteMemoria

namespace H100.InterpreteSalida

open H100.Interprete

/-- Un tramo permite detenerse en un extremo, y sólo permite avanzar dentro de W. -/
inductive Tramo (W : Nat → Prop) : Estado → Estado → Prop where
  | id (s) : Tramo W s s
  | mas {s t u} : W s.pc → Paso s t → Tramo W t u → Tramo W s u

theorem Tramo.trans {W s t u} (h : Tramo W s t) (g : Tramo W t u) : Tramo W s u := by
  induction h with
  | id => exact g
  | mas hi hp _ ih => exact .mas hi hp (ih g)

theorem Tramo.llega {W s t} (h : Tramo W s t) : Llega s t := by
  induction h with
  | id => exact .id _
  | mas _ hp _ ih => exact .mas hp ih

theorem primerExtremoUnico {W s t u} (h : Tramo W s t) (g : Tramo W s u)
    (ht : ¬ W t.pc) (hu : ¬ W u.pc) : t = u := by
  induction h with
  | id =>
    cases g with
    | id => rfl
    | mas hi => exact False.elim (ht hi)
  | mas hi hp _ ih =>
    cases g with
    | id => exact False.elim (hu hi)
    | mas _ hq resto =>
      cases pasoDeterminista hp hq
      exact ih resto ht

def DentroOUT (pc : Nat) := 92 ≤ pc ∧ pc ≤ 107
abbrev T := Tramo DentroOUT

-- Los cinco registros modificables por OUT. Todo otro registro queda en b.
def banco (b : Banco) (v p a x y : Nat) : Banco := fun i =>
  if i = 32 then v else if i = 1 then p else if i = 12 then a
  else if i = 33 then x else if i = 34 then y else b i

@[simp] private theorem leeV (b : Banco) (v p a x y : Nat) :
    banco b v p a x y 32 = v := rfl
@[simp] private theorem ponV (b : Banco) (v p a x y n : Nat) :
    pon (banco b v p a x y) 32 n = banco b n p a x y := by
  funext i
  by_cases h : i = 32 <;> simp_all [pon,banco]

@[simp] private theorem leeP (b : Banco) (v p a x y : Nat) :
    banco b v p a x y 1 = p := rfl
@[simp] private theorem ponP (b : Banco) (v p a x y n : Nat) :
    pon (banco b v p a x y) 1 n = banco b v n a x y := by
  funext i
  by_cases h : i = 1 <;> simp_all [pon,banco]

@[simp] private theorem leeA (b : Banco) (v p a x y : Nat) :
    banco b v p a x y 12 = a := rfl
@[simp] private theorem ponA (b : Banco) (v p a x y n : Nat) :
    pon (banco b v p a x y) 12 n = banco b v p n x y := by
  funext i
  by_cases h : i = 12 <;> simp_all [pon,banco]

@[simp] private theorem leeX (b : Banco) (v p a x y : Nat) :
    banco b v p a x y 33 = x := rfl
@[simp] private theorem ponX (b : Banco) (v p a x y n : Nat) :
    pon (banco b v p a x y) 33 n = banco b v p a n y := by
  funext i
  by_cases h : i = 33 <;> simp_all [pon,banco]

@[simp] private theorem leeY (b : Banco) (v p a x y : Nat) :
    banco b v p a x y 34 = y := rfl
@[simp] private theorem ponY (b : Banco) (v p a x y n : Nat) :
    pon (banco b v p a x y) 34 n = banco b v p a x n := by
  funext i
  by_cases h : i = 34 <;> simp_all [pon,banco]
private theorem f92 : programa 92 = some (.dec 32 95 93) := rfl
private theorem f93 : programa 93 = some (.inc 33 94) := rfl
private theorem f94 : programa 94 = some (.inc 12 92) := rfl
private theorem f95 : programa 95 = some (.dec 12 97 96) := rfl
private theorem f96 : programa 96 = some (.inc 32 95) := rfl
private theorem f97 : programa 97 = some (.dec 1 100 98) := rfl
private theorem f98 : programa 98 = some (.inc 34 99) := rfl
private theorem f99 : programa 99 = some (.inc 12 97) := rfl
private theorem f100 : programa 100 = some (.dec 12 102 101) := rfl
private theorem f101 : programa 101 = some (.inc 1 100) := rfl
private theorem f102 : programa 102 = some (.dec 33 104 103) := rfl
private theorem f103 : programa 103 = some (.dec 34 105 102) := rfl
private theorem f104 : programa 104 = some (.dec 34 211 105) := rfl
private theorem f105 : programa 105 = some (.dec 33 106 105) := rfl
private theorem f106 : programa 106 = some (.dec 34 107 106) := rfl
private theorem f107 : programa 107 = some (.salta 113) := rfl

-- Cada instrucción se coteja por reducción del programa original. Las tres tácticas
-- construyen un paso y normalizan sólo el acceso o la escritura del banco OUT.
local macro "incI " f:ident : tactic => `(tactic|
  (refine Tramo.mas (by dsimp only [DentroOUT]; decide) (Paso.inc $f) ?_; simp only [leeV,leeP,leeA,leeX,leeY,ponV,ponP,ponA,ponX,ponY]))
local macro "posI " f:ident " con " n:term : tactic => `(tactic|
  (refine Tramo.mas (by dsimp only [DentroOUT]; decide) (Paso.pos (v := $n) $f (by rfl)) ?_;
   simp only [leeV,leeP,leeA,leeX,leeY,ponV,ponP,ponA,ponX,ponY]))
local macro "ceroI " f:ident : tactic => `(tactic|
  refine Tramo.mas (by dsimp only [DentroOUT]; decide) (Paso.cero $f (by rfl)) ?_)

private theorem devuelveV (b : Banco) (v p a x y : Nat) :
    T ⟨95,banco b v p a x y⟩ ⟨97,banco b (v+a) p 0 x y⟩ := by
  induction a generalizing v with
  | zero => ceroI f95; exact .id _
  | succ a ih =>
    posI f95 con a
    incI f96
    exact (by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (v+1))

private theorem copiaV (b : Banco) (v p a x y : Nat) :
    T ⟨92,banco b v p a x y⟩ ⟨97,banco b (a+v) p 0 (x+v) y⟩ := by
  induction v generalizing a x with
  | zero => simpa using (Tramo.mas (by dsimp only [DentroOUT]; decide) (Paso.cero f92 (r := banco b 0 p a x y) rfl)
                        (devuelveV b 0 p a x y))
  | succ v ih =>
    posI f92 con v
    incI f93
    incI f94
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (a+1) (x+1)

private theorem devuelveP (b : Banco) (v p a x y : Nat) :
    T ⟨100,banco b v p a x y⟩ ⟨102,banco b v (p+a) 0 x y⟩ := by
  induction a generalizing p with
  | zero => ceroI f100; exact .id _
  | succ a ih =>
    posI f100 con a
    incI f101
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (p+1)

private theorem copiaP (b : Banco) (v p a x y : Nat) :
    T ⟨97,banco b v p a x y⟩ ⟨102,banco b v (a+p) 0 x (y+p)⟩ := by
  induction p generalizing a y with
  | zero => simpa using (Tramo.mas (by dsimp only [DentroOUT]; decide) (Paso.cero f97 (r := banco b v 0 a x y) rfl)
                        (devuelveP b v 0 a x y))
  | succ p ih =>
    posI f97 con p
    incI f98
    incI f99
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (a+1) (y+1)

private theorem limpiaY (b : Banco) (v p a x y : Nat) :
    T ⟨106,banco b v p a x y⟩ ⟨113,banco b v p a x 0⟩ := by
  induction y with
  | zero => ceroI f106; exact .mas (by dsimp only [DentroOUT]; decide) (Paso.salta f107) (.id _)
  | succ y ih => posI f106 con y; exact ih

private theorem limpiaXY (b : Banco) (v p a x y : Nat) :
    T ⟨105,banco b v p a x y⟩ ⟨113,banco b v p a 0 0⟩ := by
  induction x with
  | zero => ceroI f105; exact limpiaY b v p a 0 y
  | succ x ih => posI f105 con x; exact ih

theorem comparaLiteral (b : Banco) (v p a x y : Nat) :
    T ⟨102,banco b v p a x y⟩ ⟨if x=y then 211 else 113,banco b v p a 0 0⟩ := by
  induction x generalizing y with
  | zero =>
    ceroI f102
    cases y with
    | zero => ceroI f104; exact .id _
    | succ y => posI f104 con y; exact limpiaXY b v p a 0 y
  | succ x ih =>
    posI f102 con x
    cases y with
    | zero => ceroI f103; exact limpiaXY b v p a x 0
    | succ y =>
      posI f103 con y
      simpa only [Nat.succ.injEq] using ih y

/-- Contrato incluso con basura en los tres auxiliares; el marco externo es arbitrario. -/
theorem OUTgeneral (b : Banco) (v p a x y : Nat) :
    T ⟨92,banco b v p a x y⟩
      ⟨if x+v=y+p then 211 else 113,banco b (a+v) p 0 0 0⟩ := by
  apply (copiaV b v p a x y).trans
  apply (copiaP b (a+v) p 0 (x+v) y).trans
  simpa using comparaLiteral b (a+v) p 0 (x+v) (y+p)

theorem OUTliteral (b : Banco) (v p : Nat) :
    T ⟨92,banco b v p 0 0 0⟩ ⟨if v=p then 211 else 113,banco b v p 0 0 0⟩ := by
  simpa using OUTgeneral b v p 0 0 0

theorem OUTaceptaIff (b : Banco) (v p : Nat) :
    (∃ c, T ⟨92,banco b v p 0 0 0⟩ ⟨211,c⟩) ↔ v=p := by
  constructor
  · rintro ⟨c,h⟩
    by_cases hn : v = p
    · exact hn
    apply False.elim
    have g := OUTliteral b v p
    simp only [hn, ↓reduceIte] at g
    have eq := primerExtremoUnico h g (by dsimp only [DentroOUT]; decide) (by dsimp only [DentroOUT]; decide)
    exact (by decide : (211:Nat) ≠ 113) (congrArg Estado.pc eq)
  · intro h
    exact ⟨_,by simpa [h] using OUTliteral b v p⟩

theorem OUTcontinuaIff (b : Banco) (v p : Nat) :
    (∃ c, T ⟨92,banco b v p 0 0 0⟩ ⟨113,c⟩) ↔ v≠p := by
  constructor
  · rintro ⟨c,h⟩ he
    subst v
    have g := OUTliteral b p p
    simp only [↓reduceIte] at g
    have eq := primerExtremoUnico h g (by dsimp only [DentroOUT]; decide) (by dsimp only [DentroOUT]; decide)
    exact (by decide : (113:Nat) ≠ 211) (congrArg Estado.pc eq)
  · intro h
    exact ⟨_,by simpa [h] using OUTliteral b v p⟩

#print axioms OUTgeneral
#print axioms OUTaceptaIff
#print axioms OUTcontinuaIff

end H100.InterpreteSalida
