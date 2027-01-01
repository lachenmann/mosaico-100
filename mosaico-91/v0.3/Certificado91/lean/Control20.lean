import Puente19
namespace E20.Par
open E19.Barrido E19.Contadores E19.Carga Etapa15
set_option maxHeartbeats 2000000

inductive Aux (R : Type) where
  | b | q | a | d | t | u | otro (r : R)
  deriving DecidableEq
inductive S (T : Type) where
  | start
  | start1
  | start2
  | start3
  | sq
  | sqx
  | sqx1
  | sqback
  | sqbackx
  | sqagain
  | sqnext
  | sqnextx
  | sqnextx1
  | sqnextback
  | sqnextbackx
  | plus
  | mul1
  | mul1x
  | mul1x1
  | mul1back
  | mul1backx
  | mul1again
  | mul1next
  | mul1nextx
  | mul1nextx1
  | mul1nextback
  | mul1nextbackx
  | mul2
  | mul2x
  | mul2x1
  | mul2back
  | mul2backx
  | mul2again
  | mul2next
  | mul2nextx
  | mul2nextx1
  | mul2nextback
  | mul2nextbackx
  | wipe
  | cmp
  | last
  | test
  | save
  | recover
  | excess
  | restore
  | restorex
  | done
  | doneB
  | doneQ
  | next
  | branch
  | carry
  | carry1
  | update
  | updatex
  | updatex1
  | updateback
  | updatebackx
  | updateagain
  | updatenext
  | updatenextx
  | updatenextx1
  | updatenextback
  | updatenextbackx
  | dropB
  | dropQ
  | change
  | changex
  | reset
  | resetQ
  | transfer
  | transferx
  | restart
  | restart1
  | restart2
  | restart3
  | run (s : T)
  deriving DecidableEq

variable {T R : Type} [DecidableEq R] (P : Programa T (Reg (Aux R)))

def eleva : Op T (Reg (Aux R)) → Op (S T) (Reg (Aux R))
  | .inc r s => .inc r (.run s)
  | .dec r z p => .dec r (.run z) (.run p)
  | .lee z t => .lee (.run z) (fun b => .run (t b))

def lectorPar : Programa (S T) (Reg (Aux R)) where
  inicio := .start
  fin := .run P.fin
  codigo
    | .start => .inc .peso .start1
    | .start1 => .inc .tmp .start2
    | .start2 => .inc (.aux .b) .start3
    | .start3 => .inc (.aux .b) .sq
    | .sq => .dec (.aux .b) .sqback .sqx
    | .sqx => .inc (.aux .t) .sqx1
    | .sqx1 => .inc (.aux .u) .sq
    | .sqback => .dec (.aux .u) .sqagain .sqbackx
    | .sqbackx => .inc (.aux .b) .sqback
    | .sqagain => .dec (.aux .t) .plus .sqnext
    | .sqnext => .dec (.aux .b) .sqnextback .sqnextx
    | .sqnextx => .inc (.aux .q) .sqnextx1
    | .sqnextx1 => .inc (.aux .u) .sqnext
    | .sqnextback => .dec (.aux .u) .sqagain .sqnextbackx
    | .sqnextbackx => .inc (.aux .b) .sqnextback
    | .plus => .inc (.aux .q) .mul1
    | .mul1 => .dec (.aux .q) .mul1back .mul1x
    | .mul1x => .inc (.aux .t) .mul1x1
    | .mul1x1 => .inc (.aux .u) .mul1
    | .mul1back => .dec (.aux .u) .mul1again .mul1backx
    | .mul1backx => .inc (.aux .q) .mul1back
    | .mul1again => .dec (.aux .t) .mul2 .mul1next
    | .mul1next => .dec .tmp .mul1nextback .mul1nextx
    | .mul1nextx => .inc (.aux .a) .mul1nextx1
    | .mul1nextx1 => .inc (.aux .u) .mul1next
    | .mul1nextback => .dec (.aux .u) .mul1again .mul1nextbackx
    | .mul1nextbackx => .inc .tmp .mul1nextback
    | .mul2 => .dec .tmp .mul2back .mul2x
    | .mul2x => .inc (.aux .t) .mul2x1
    | .mul2x1 => .inc (.aux .u) .mul2
    | .mul2back => .dec (.aux .u) .mul2again .mul2backx
    | .mul2backx => .inc .tmp .mul2back
    | .mul2again => .dec (.aux .t) .wipe .mul2next
    | .mul2next => .dec (.aux .a) .mul2nextback .mul2nextx
    | .mul2nextx => .inc (.aux .d) .mul2nextx1
    | .mul2nextx1 => .inc (.aux .u) .mul2next
    | .mul2nextback => .dec (.aux .u) .mul2again .mul2nextbackx
    | .mul2nextbackx => .inc (.aux .a) .mul2nextback
    | .wipe => .dec (.aux .a) .cmp .wipe
    | .cmp => .dec (.aux .d) .last .test
    | .last => .dec .v .done .recover
    | .test => .dec .v .excess .save
    | .save => .inc (.aux .t) .cmp
    | .recover => .inc (.aux .t) .restore
    | .excess => .dec (.aux .d) .restore .excess
    | .restore => .dec (.aux .t) .next .restorex
    | .restorex => .inc .v .restore
    | .done => .dec (.aux .t) .doneB .done
    | .doneB => .dec (.aux .b) .doneQ .doneB
    | .doneQ => .dec (.aux .q) (.run P.inicio) .doneQ
    | .next => .dec .tmp .next .branch
    | .branch => .dec .tmp .reset .carry
    | .carry => .inc .tmp .carry1
    | .carry1 => .inc .peso .update
    | .update => .dec (.aux .b) .updateback .updatex
    | .updatex => .inc (.aux .t) .updatex1
    | .updatex1 => .inc (.aux .u) .update
    | .updateback => .dec (.aux .u) .updateagain .updatebackx
    | .updatebackx => .inc (.aux .b) .updateback
    | .updateagain => .dec (.aux .t) .dropB .updatenext
    | .updatenext => .dec (.aux .q) .updatenextback .updatenextx
    | .updatenextx => .inc (.aux .a) .updatenextx1
    | .updatenextx1 => .inc (.aux .u) .updatenext
    | .updatenextback => .dec (.aux .u) .updateagain .updatenextbackx
    | .updatenextbackx => .inc (.aux .q) .updatenextback
    | .dropB => .dec (.aux .b) .dropQ .dropB
    | .dropQ => .dec (.aux .q) .change .dropQ
    | .change => .dec (.aux .a) .sq .changex
    | .changex => .inc (.aux .b) .change
    | .reset => .dec (.aux .b) .resetQ .reset
    | .resetQ => .dec (.aux .q) .transfer .resetQ
    | .transfer => .dec .peso .restart .transferx
    | .transferx => .inc .tmp .transfer
    | .restart => .inc .tmp .restart1
    | .restart1 => .inc .peso .restart2
    | .restart2 => .inc (.aux .b) .restart3
    | .restart3 => .inc (.aux .b) .sq
    | .run s => eleva (P.codigo s)

def f (v i p b q a d t u : Nat) : Reg (Aux R) → Nat
  | .v => v
  | .peso => i
  | .tmp => p
  | .aux r => match r with
    | .b => b
    | .q => q
    | .a => a
    | .d => d
    | .t => t
    | .u => u
    | .otro _ => 0


def cargo : S T → Nat
  | .plus => 1
  | _ => 0

inductive Cabe : Nat → S T → Mem (Reg (Aux R)) → Prop
  | finito {n w} : Cabe n (.run P.fin) w
  | sigue {n s w} : Cabe n (paso (lectorPar P) s w).1 (paso (lectorPar P) s w).2 →
       Cabe (n + cargo s) s w

theorem sinCuenta (s : S T) (w : Mem (Reg (Aux R))) :
    Para (lectorPar P).fin (paso (lectorPar P)) s w ↔ ∃ n, Cabe P n s w := by
  constructor
  · intro h
    induction h with
    | finito => exact ⟨0,.finito⟩
    | siguiente _ ih =>
      obtain ⟨n,e⟩ := ih
      exact ⟨_,.sigue e⟩
  · rintro ⟨n,h⟩
    induction h with
    | finito => exact .finito
    | sigue _ ih => exact .siguiente ih

def ok (n : Nat) (s : S T) (v i p b q a d t u : Nat) :=
  Cabe P n s ([],f v i p b q a d t u)

theorem av {s l : S T} {N n v i p b q a d t u V I J B Q A D H U : Nat}
    (hc : N=n+cargo s) (hn : s ≠ (lectorPar P).fin)
    (h : paso (lectorPar P) s ([],f v i p b q a d t u) = (l,[],f V I J B Q A D H U)) :
    ok P N s v i p b q a d t u ↔ ok P n l V I J B Q A D H U := by
  subst N
  unfold ok
  constructor
  · intro e
    generalize he : n+cargo s=m at e
    cases e with
    | finito => exact False.elim (hn rfl)
    | @sigue j _ _ e =>
      have hnj : n=j := Nat.add_right_cancel he
      subst j
      rw [h] at e
      exact e
  · intro e
    apply Cabe.sigue
    rw [h]
    exact e

macro "anda" : tactic =>
  `(tactic| (apply av _ (by rfl) (by intro h; cases h); refine Prod.ext rfl (Prod.ext rfl ?_); funext r; cases r <;> first | rfl | (rename_i j; cases j <;> rfl)))

theorem instruccion (s : T) (w : Mem (Reg (Aux R))) :
    paso (lectorPar P) (.run s) w = (.run (paso P s w).1,(paso P s w).2) := by
  simp only [paso,lectorPar]
  cases P.codigo s with
  | inc => rfl
  | lee => cases w with | mk bs g => cases bs <;> rfl
  | dec r z t => by_cases hz : w.2 r=0 <;> simp [evalua,eleva,hz]


theorem continua (n : Nat) (s : T) (w : Mem (Reg (Aux R))) :
    Cabe P n (.run s) w ↔ Para P.fin (paso P) s w := by
  constructor
  · intro h
    have hh := (sinCuenta P _ _).mpr ⟨n,h⟩
    clear h
    generalize eq : S.run s = t at hh
    induction hh generalizing s with
    | finito =>
      change S.run s = .run P.fin at eq
      cases eq
      exact .finito
    | @siguiente l w _ ih =>
      subst l
      rw [instruccion] at ih
      exact .siguiente (ih _ rfl)
  · intro h
    induction h with
    | finito => exact .finito
    | @siguiente s w _ ih =>
      refine Cabe.sigue (n:=n) (s:=.run s) ?_
      rw [instruccion]
      exact ih

#print axioms sinCuenta
#print axioms continua
end E20.Par

