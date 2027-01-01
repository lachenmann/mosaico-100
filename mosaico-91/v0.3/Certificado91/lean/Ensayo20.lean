import Bucles20
namespace E20.Par
open E19.Barrido E19.Contadores E19.Carga Etapa15
set_option maxHeartbeats 2000000
variable {T R : Type} [DecidableEq R] (P : Programa T (Reg (Aux R)))


def aceptaDos (i p : Nat) := Para P.fin (paso P) P.inicio ([],reg 0 i p)

def ensayo (n v i p : Nat) := ok P n .sq v i p (B i) 0 0 0 0 0

variable (n : Nat)

theorem limpieza (i p b q t : Nat) :
    ok P n .done 0 i p b q 0 0 t 0 ↔ aceptaDos P i p := by
  rw [m_done,m_doneB,m_doneQ]
  have hf : (f 0 i p 0 0 0 0 0 0 : Reg (Aux R) → Nat) = reg 0 i p := by
    funext r; cases r <;> first | rfl | (rename_i j; cases j <;> rfl)
  unfold ok aceptaDos
  rw [hf,continua]

theorem compara (v i p b q d t : Nat) :
    ok P n .cmp v i p b q 0 d t 0 ↔
    if v=d then aceptaDos P i p else ok P n .next (v+t) i p b q 0 0 0 0 := by
  induction d generalizing v t with
  | zero =>
    refine Iff.trans (b:=ok P n .last v i p b q 0 0 t 0) (by anda) ?_
    cases v with
    | zero =>
      rw [ite_eq_left rfl, ← limpieza P n i p b q t]
      anda
    | succ v =>
      rw [ite_eq_right (Nat.succ_ne_zero v)]
      refine Iff.trans (b:=ok P n .recover v i p b q 0 0 t 0) (by anda) ?_
      refine Iff.trans (b:=ok P n .restore v i p b q 0 0 (t+1) 0) (by anda) ?_
      rw [m_restore,show v+(t+1)=v+1+t by omega]
  | succ d ih =>
    refine Iff.trans (b:=ok P n .test v i p b q 0 d t 0) (by anda) ?_
    cases v with
    | zero =>
      rw [ite_eq_right (Nat.zero_ne_add_one _)]
      refine Iff.trans (b:=ok P n .excess 0 i p b q 0 d t 0) (by anda) ?_
      rw [m_excess,m_restore]
    | succ v =>
      refine Iff.trans (b:=ok P n .save v i p b q 0 d t 0) (by anda) ?_
      refine Iff.trans (b:=ok P n .cmp v i p b q 0 d (t+1) 0) (by anda) ?_
      rw [ih,show v+(t+1)=v+1+t by omega]
      simp only [Nat.succ.injEq]

theorem prueba (v i p : Nat) :
    ensayo P (n+1) v i p ↔
    if v=q i*p^2 then aceptaDos P i p else ok P n .next v i p (B i) (q i) 0 0 0 0 := by
  unfold ensayo
  rw [p_sq,Nat.zero_add]
  refine Iff.trans (b:=ok P n .mul1 v i p (B i) (B i*B i+1) 0 0 0 0) (by anda) ?_
  rw [p_mul1,Nat.zero_add,p_mul2,Nat.zero_add,m_wipe,compara]
  rw [show B i*B i+1=q i by rw [q,Nat.pow_two]]
  rw [show p*(q i*p)=q i*p^2 by rw [Nat.pow_two,←Nat.mul_assoc,Nat.mul_comm p,Nat.mul_assoc]]
  rw [Nat.add_zero]

theorem sinPrueba (v i p : Nat) : ¬ ensayo P 0 v i p := by
  unfold ensayo
  rw [p_sq,Nat.zero_add]
  intro h
  generalize he : (0:Nat)=l at h
  unfold ok at h
  generalize hs : S.plus (T:=T) = s at h
  cases h with
  | finito => cases hs
  | @sigue k s _ _ =>
    subst s
    change 0=k+1 at he
    omega

theorem inicial (v : Nat) :
    Cabe P n .start ([],reg v 0 0) ↔ ensayo P n v 1 1 := by
  have hf : (reg v 0 0 : Reg (Aux R) → Nat) = f v 0 0 0 0 0 0 0 0 := by
    funext r; cases r <;> first | rfl | (rename_i j; cases j <;> rfl)
  rw [hf]
  change ok P n .start v 0 0 0 0 0 0 0 0 ↔ _
  refine Iff.trans (b:=ok P n .start1 v 1 0 0 0 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .start2 v 1 1 0 0 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .start3 v 1 1 1 0 0 0 0 0) (by anda) ?_
  unfold ensayo
  anda

theorem reinicia (v i : Nat) :
    ok P n .next v i 1 (B i) (q i) 0 0 0 0 ↔ ensayo P n v 1 (i+1) := by
  refine Iff.trans (b:=ok P n .branch v i 0 (B i) (q i) 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .reset v i 0 (B i) (q i) 0 0 0 0) (by anda) ?_
  rw [m_reset,m_resetQ,m_transfer,Nat.zero_add]
  refine Iff.trans (b:=ok P n .restart1 v 0 (i+1) 0 0 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .restart2 v 1 (i+1) 0 0 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .restart3 v 1 (i+1) 1 0 0 0 0 0) (by anda) ?_
  unfold ensayo
  anda

theorem avanza (v i p : Nat) :
    ok P n .next v i (p+2) (B i) (q i) 0 0 0 0 ↔ ensayo P n v (i+1) (p+1) := by
  refine Iff.trans (b:=ok P n .branch v i (p+1) (B i) (q i) 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .carry v i p (B i) (q i) 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .carry1 v i (p+1) (B i) (q i) 0 0 0 0) (by anda) ?_
  refine Iff.trans (b:=ok P n .update v (i+1) (p+1) (B i) (q i) 0 0 0 0) (by anda) ?_
  rw [p_update,Nat.zero_add,m_dropB,m_dropQ,m_change,Nat.zero_add]
  exact Iff.rfl

#print axioms compara
#print axioms prueba
#print axioms avanza
#print axioms reinicia
end E20.Par

