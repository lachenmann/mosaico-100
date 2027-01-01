import Contadores19
import Puente18
namespace E19.Carga
open E19.Barrido E19.Contadores E18.Puente E16.Lector
inductive Reg (R : Type) where
  | v | peso | tmp | aux (r : R)
  deriving DecidableEq
inductive Estado (S : Type) where
  | inicia | lee | baja (b : Bool) | suma | dup (b : Bool) | dup2 (b : Bool)
  | pasa | sube | limpia | corre (s : S)
  deriving DecidableEq

variable {R S : Type} [DecidableEq R] (P : Programa S (Reg R))

def eleva : Op S (Reg R) → Op (Estado S) (Reg R)
  | .inc r s => .inc r (.corre s)
  | .dec r z p => .dec r (.corre z) (.corre p)
  | .lee z t => .lee (.corre z) (fun b => .corre (t b))

def programa : Programa (Estado S) (Reg R) where
  inicio := .inicia
  fin := .corre P.fin
  codigo
    | .inicia => .inc .peso .lee
    | .lee => .lee .limpia .baja
    | .baja b => .dec .peso .pasa (if b then .suma else .dup false)
    | .suma => .inc .v (.dup true)
    | .dup b => .inc .tmp (.dup2 b)
    | .dup2 b => .inc .tmp (.baja b)
    | .pasa => .dec .tmp .lee .sube
    | .sube => .inc .peso .pasa
    | .limpia => .dec .peso (.corre P.inicio) .limpia
    | .corre s => eleva (P.codigo s)

def reg (v p t : Nat) : Reg R → Nat
  | .v => v
  | .peso => p
  | .tmp => t
  | .aux _ => 0

def estado (s : Estado S) (bs : List Bool) (v p t : Nat) :=
  Para (programa P).fin (paso (programa P)) s (bs,reg v p t)

theorem transita {s : Estado S} {w : Mem (Reg R)}
    (h : s ≠ (programa P).fin) :
    Para (programa P).fin (paso (programa P)) s w ↔
    Para (programa P).fin (paso (programa P))
       (paso (programa P) s w).1 (paso (programa P) s w).2 := by
  constructor
  · intro a
    cases a with
    | finito => exact False.elim (h rfl)
    | siguiente t => exact t
  · exact .siguiente

theorem av {s t : Estado S} {bs cs : List Bool} {v p k a d e : Nat}
    (h : s ≠ (programa P).fin)
    (he : paso (programa P) s (bs,reg v p k) = (t,cs,reg a d e)) :
    estado P s bs v p k ↔ estado P t cs a d e := by
  unfold estado
  rw [transita P h, he]

set_option linter.unusedSimpArgs false in
macro "salta" : tactic =>
  `(tactic| (apply av _ (by simp [programa]); simp [paso,programa,evalua,reg,quita,agrega]; try (funext i; cases i <;> simp [quita,agrega,reg])))

theorem limpia (v p : Nat) :
    estado P .limpia [] v p 0 ↔ estado P (.corre P.inicio) [] v 0 0 := by
  induction p with
  | zero => salta
  | succ p ih => rw [←ih]; salta

theorem pasa (bs : List Bool) (v p t : Nat) :
    estado P .pasa bs v p t ↔ estado P .lee bs v (p+t) 0 := by
  induction t generalizing p with
  | zero => salta
  | succ t ih =>
    rw [show p+(t+1)=p+1+t by omega,←ih]
    exact Iff.trans (show _ ↔ estado P .sube bs v p t by salta) (by salta)

theorem baja (b : Bool) (bs : List Bool) (v p t : Nat) :
    estado P (.baja b) bs v p t ↔
      estado P .lee bs (if b then v+p else v) (t+2*p) 0 := by
  induction p generalizing v t with
  | zero =>
    simp only [Nat.add_zero,Nat.mul_zero,ite_self]
    rw [← Nat.zero_add t,← pasa]
    salta
  | succ p ih =>
    let a := if b then v+1 else v
    have ha : (if b then v+(p+1) else v)=(if b then a+p else a) := by
      cases b <;> simp [a] <;> omega
    rw [ha,show t+2*(p+1)=t+2+2*p by omega,←ih]
    refine Iff.trans (b:=estado P (.dup b) bs a p t) ?_ ?_
    · cases b with
      | false => dsimp [a]; salta
      | true =>
        dsimp [a]
        exact Iff.trans (show _ ↔ estado P .suma bs v p t by salta) (by salta)
    · exact Iff.trans (show _ ↔ estado P (.dup2 b) bs a p (t+1) by salta) (by salta)

theorem binario (ps : List Bool) (v p : Nat) :
    estado P .lee (ps++[true]) v p 0 ↔
    estado P (.corre P.inicio) [] (v+p*numero ps) 0 0 := by
  induction ps generalizing v p with
  | nil =>
    have h : estado P .lee ([]++[true]) v p 0 ↔ estado P (.baja true) [] v p 0 := by salta
    have g : estado P .lee [] (v+p) (2*p) 0 ↔ estado P .limpia [] (v+p) (2*p) 0 := by salta
    rw [h,baja]
    simp only [ite_true,Nat.zero_add,numero,Nat.mul_one]
    exact g.trans (limpia P _ _)
  | cons b ps ih =>
    have h : estado P .lee ((b::ps)++[true]) v p 0 ↔
        estado P (.baja b) (ps++[true]) v p 0 := by salta
    rw [h,baja,ih]
    have hv : (if b then v+p else v) + (0+2*p)*numero ps = v+p*numero (b::ps) := by
      cases b <;> simp [numero] <;> grind
    rw [hv]

theorem carga (ps : List Bool) :
    acepta (programa P) ps ↔ estado P (.corre P.inicio) [] (numero ps) 0 0 := by
  have e : (Contadores.inicial ps : Mem (Reg R)) = (ps++[true],reg 0 0 0) := by
    unfold Contadores.inicial
    congr 1
    funext i
    cases i <;> rfl
  rw [acepta,e]
  change estado P .inicia _ 0 0 0 ↔ _
  have h : estado P .inicia (ps++[true]) 0 0 0 ↔ estado P .lee (ps++[true]) 0 1 0 := by salta
  rw [h,binario,Nat.one_mul,Nat.zero_add]

theorem instruccion (s : S) (w : Mem (Reg R)) :
    paso (programa P) (.corre s) w = (.corre (paso P s w).1,(paso P s w).2) := by
  simp only [paso,programa]
  cases P.codigo s with
  | inc => rfl
  | lee => cases w with | mk bs f => cases bs <;> rfl
  | dec r z t => by_cases hz : w.2 r=0 <;> simp [evalua,eleva,hz]

theorem continua (s : S) (w : Mem (Reg R)) :
    Para (programa P).fin (paso (programa P)) (.corre s) w ↔ Para P.fin (paso P) s w := by
  constructor
  · intro h
    generalize eq : Estado.corre s = t at h
    induction h generalizing s with
    | finito =>
      change Estado.corre s = .corre P.fin at eq
      cases eq
      exact .finito
    | @siguiente u w _ ih =>
      subst u
      rw [instruccion] at ih
      exact .siguiente (ih _ rfl)
  · intro h
    induction h with
    | finito => exact .finito
    | siguiente _ ih =>
      apply Para.siguiente
      rw [instruccion]
      exact ih

def num (v : Nat) := Para P.fin (paso P) P.inicio ([],reg v 0 0)
def motor := cinta (plan (programa P))

theorem lector (ps : List Bool) :
    (∃ k, E18.Cinta.Admite (motor P) ps k) ↔ num P (numero ps) := by
  rw [motor,correcto,carga]
  exact continua P _ _

def Universal := ∀ v, 0<v → (num P v ↔ ∃ s, ronda v s=true)

theorem enlace : Ejecuta (motor P) ↔ Universal P := by
  constructor
  · intro h v hv
    obtain ⟨ps,rfl⟩ := representa hv
    exact (lector P ps).symm.trans (h ps)
  · intro h ps
    have hp : 0 < numero ps := by
      induction ps with
      | nil => decide
      | cons b ps ih => rw [numero]; omega
    exact (lector P ps).trans (h _ hp)

#print axioms baja
#print axioms binario
#print axioms carga
#print axioms continua
#print axioms lector
#print axioms enlace
end E19.Carga
