import InterpreteSalida
import InterpretePilas

namespace H100.InterpreteAcceso

open H100.Interprete
open H100.InterpreteMemoria

-- Memoria, prefijo, índice pendiente, valor, objetivo, opcode y banderas de 86,87,89.
def banco (b : Banco) (s pre r v p op f g h : Nat) : Banco := fun i =>
  if i = 39 then s else if i = 36 then pre else if i = 26 then r
  else if i = 32 then v else if i = 1 then p else if i = 25 then op
  else if i = 29 then f else if i = 30 then g else if i = 31 then h
  else if i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 12 ∨ i = 33 ∨ i = 34 then 0 else b i

@[simp] private theorem leeR (b : Banco) (s pre r v p op f g h : Nat) :
    banco b s pre r v p op f g h 26 = r := rfl
@[simp] private theorem ponR (b : Banco) (s pre r v p op f g h n : Nat) :
    pon (banco b s pre r v p op f g h) 26 n = banco b s pre n v p op f g h := by
  funext i
  by_cases hi : i=26 <;> simp_all [pon,banco]

@[simp] private theorem leeO (b : Banco) (s pre r v p op f g h : Nat) :
    banco b s pre r v p op f g h 25 = op := rfl
@[simp] private theorem ponO (b : Banco) (s pre r v p op f g h n : Nat) :
    pon (banco b s pre r v p op f g h) 25 n = banco b s pre r v p n f g h := by
  funext i
  by_cases hi : i=25 <;> simp_all [pon,banco]

@[simp] private theorem leeF (b : Banco) (s pre r v p op f g h : Nat) :
    banco b s pre r v p op f g h 29 = f := rfl
@[simp] private theorem ponF (b : Banco) (s pre r v p op f g h n : Nat) :
    pon (banco b s pre r v p op f g h) 29 n = banco b s pre r v p op n g h := by
  funext i
  by_cases hi : i=29 <;> simp_all [pon,banco]

@[simp] private theorem leeG (b : Banco) (s pre r v p op f g h : Nat) :
    banco b s pre r v p op f g h 30 = g := rfl
@[simp] private theorem ponG (b : Banco) (s pre r v p op f g h n : Nat) :
    pon (banco b s pre r v p op f g h) 30 n = banco b s pre r v p op f n h := by
  funext i
  by_cases hi : i=30 <;> simp_all [pon,banco]

@[simp] private theorem leeH (b : Banco) (s pre r v p op f g h : Nat) :
    banco b s pre r v p op f g h 31 = h := rfl
@[simp] private theorem ponH (b : Banco) (s pre r v p op f g h n : Nat) :
    pon (banco b s pre r v p op f g h) 31 n = banco b s pre r v p op f g n := by
  funext i
  by_cases hi : i=31 <;> simp_all [pon,banco]

private theorem encajaMem (b : Banco) (s pre r v p op f g h s' v' : Nat) :
    H100.InterpretePilas.banco .mem (banco b s pre r v p op f g h) s' v' 0 0 0 =
    banco b s' pre r v' p op f g h := by
  funext i
  by_cases hs : i=39 <;> by_cases hv : i=32 <;> by_cases hd : i=5 <;>
    by_cases ha : i=3 <;> by_cases hb : i=4 <;>
    simp_all [H100.InterpretePilas.banco,H100.InterpretePilas.reg,banco]

private theorem encajaPre (b : Banco) (s pre r v p op f g h s' v' : Nat) :
    H100.InterpretePilas.banco .prefijo (banco b s pre r v p op f g h) s' v' 0 0 0 =
    banco b s s' r v' p op f g h := by
  funext i
  by_cases hs : i=36 <;> by_cases hv : i=32 <;> by_cases hd : i=5 <;>
    by_cases ha : i=3 <;> by_cases hb : i=4 <;>
    simp_all [H100.InterpretePilas.banco,H100.InterpretePilas.reg,banco]

private theorem encajaOUT (b : Banco) (s pre r v p op f g h : Nat) :
    H100.InterpreteSalida.banco (banco b s pre r v p op f g h) v p 0 0 0 =
    banco b s pre r v p op f g h := by
  funext i
  by_cases hv : i=32 <;> by_cases hp : i=1 <;> by_cases ha : i=12 <;>
    by_cases hx : i=33 <;> by_cases hy : i=34 <;> simp_all [H100.InterpreteSalida.banco,banco]

private theorem sacaMem (b : Banco) (s pre r p op f g h : Nat) :
    Llega ⟨171,banco b s pre r 0 p op f g h⟩
      ⟨181,banco b (saca s).2 pre r (saca s).1 p op f g h⟩ := by
  simpa only [encajaMem,Nat.zero_add,H100.InterpretePilas.sacaPC,Nat.reduceAdd] using H100.InterpretePilas.sacaLiteral .mem
    (banco b s pre r 0 p op f g h) s 0 0

private theorem metePre (b : Banco) (s pre r v p op f g h : Nat) :
    Llega ⟨184,banco b s pre r v p op f g h⟩
      ⟨197,banco b s (mete v pre) r 0 p op f g h⟩ := by
  simpa only [encajaPre,H100.InterpretePilas.metePC,Nat.reduceAdd] using H100.InterpretePilas.meteLiteral .prefijo
    (banco b s pre r v p op f g h) pre v 0 0
private theorem f84 : programa 84 = some (.dec 25 212 85) := rfl
private theorem f85 : programa 85 = some (.dec 26 89 86) := rfl
private theorem f86 : programa 86 = some (.inc 29 171) := rfl
private theorem f87 : programa 87 = some (.inc 30 184) := rfl
private theorem f88 : programa 88 = some (.salta 85) := rfl
private theorem f89 : programa 89 = some (.inc 31 171) := rfl
private theorem f90 : programa 90 = some (.dec 25 108 91) := rfl
private theorem f91 : programa 91 = some (.dec 25 109 92) := rfl
private theorem f181 : programa 181 = some (.dec 29 182 87) := rfl
private theorem f182 : programa 182 = some (.dec 31 183 90) := rfl
private theorem f197 : programa 197 = some (.dec 30 198 88) := rfl

local macro "incR " f:ident : tactic => `(tactic|
  (refine Llega.mas (Paso.inc $f) ?_; simp only [leeR,leeO,leeF,leeG,leeH,ponR,ponO,ponF,ponG,ponH]))
local macro "posR " f:ident " con " n:term : tactic => `(tactic|
  (refine Llega.mas (Paso.pos (v := $n) $f (by rfl)) ?_;
   simp only [leeR,leeO,leeF,leeG,leeH,ponR,ponO,ponF,ponG,ponH]))
local macro "ceroR " f:ident : tactic => `(tactic|
  refine Llega.mas (Paso.cero $f (by rfl)) ?_)

theorem localizaLiteral (b : Banco) (s pre r p op : Nat) :
    Llega ⟨85,banco b s pre r 0 p op 0 0 0⟩
      ⟨89,banco b (baja s pre r).1 (baja s pre r).2 0 0 p op 0 0 0⟩ := by
  induction r generalizing s pre with
  | zero => ceroR f85; exact .id _
  | succ r ih =>
    posR f85 con r
    incR f86
    apply (sacaMem b s pre r p op 1 0 0).trans
    posR f181 con 0
    incR f87
    apply (metePre b (saca s).2 pre r (saca s).1 p op 0 1 0).trans
    posR f197 con 0
    exact .mas (Paso.salta f88) (ih (saca s).2 (mete (saca s).1 pre))

private theorem celdaOUT (b : Banco) (s pre p : Nat) :
    Llega ⟨89,banco b s pre 0 0 p 2 0 0 0⟩
      ⟨92,banco b (saca s).2 pre 0 (saca s).1 p 0 0 0 0⟩ := by
  incR f89
  apply (sacaMem b s pre 0 p 2 0 0 1).trans
  ceroR f181
  posR f182 con 0
  posR f90 con 1
  posR f91 con 0
  exact .id _

/-- Para un OUT ya seleccionado, el valor es exactamente la lectura de la
    memoria inicial en su índice arbitrario, y el control llega a su frontera. -/
theorem OUTseleccionado (b : Banco) (s r p : Nat) :
    Llega ⟨84,banco b s 0 r 0 p 3 0 0 0⟩
      ⟨if lee s r = p then 211 else 113,
       banco b (saca (baja s 0 r).1).2 (baja s 0 r).2 0 (lee s r) p 0 0 0 0⟩ := by
  posR f84 con 2
  apply (localizaLiteral b s 0 r p 2).trans
  apply (celdaOUT b (baja s 0 r).1 (baja s 0 r).2 p).trans
  have hw := H100.InterpreteSalida.OUTliteral
    (banco b (saca (baja s 0 r).1).2 (baja s 0 r).2 0 (lee s r) p 0 0 0 0) (lee s r) p
  simpa only [encajaOUT,apuntado] using hw.llega


-- Si un camino termina en t y un tramo determinista alcanza un terminal sin
-- volver a salir de t, el primer extremo prohibido sólo puede ser ese terminal.
private theorem encuentro {W s t u} (cam : Llega s t)
    (seg : H100.InterpreteSalida.Tramo W s u) (ht : ¬ W t.pc)
    (finalU : ∀ q, ¬ Paso u q) : t = u := by
  induction cam with
  | id =>
    cases seg with
    | id => rfl
    | mas hi => exact False.elim (ht hi)
  | mas p _ ih =>
    cases seg with
    | id => exact False.elim (finalU _ p)
    | mas _ p' resto =>
      cases pasoDeterminista p p'
      exact ih resto ht

/-- Aceptar desde un OUT antes de retornar al selector de destino exige
    que fuera precisamente el registro externo pedido. -/
theorem aceptaOUTImplicaEmision (b : Banco) (s r p : Nat) (hp : 0<p) (c : Banco)
    (acepta : H100.InterpreteSalida.Tramo (fun k => k ≠ 113)
      ⟨84,banco b s 0 r 0 p 3 0 0 0⟩ ⟨211,c⟩) : lee s r = p ∧ 0 < lee s r := by
  by_cases h : lee s r = p
  · exact ⟨h,by simpa only [h] using hp⟩
  · have cam := OUTseleccionado b s r p
    simp only [h,↓reduceIte] at cam
    have eq := encuentro cam acepta (by simp) (aceptaTerminal c)
    exact False.elim ((by decide : (113:Nat) ≠ 211) (congrArg Estado.pc eq))

#print axioms aceptaOUTImplicaEmision
#print axioms localizaLiteral
#print axioms OUTseleccionado

end H100.InterpreteAcceso
