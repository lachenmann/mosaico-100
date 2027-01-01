import Control20
namespace E20.Par
open E19.Barrido E19.Contadores E19.Carga Etapa15
set_option maxHeartbeats 2000000
variable {T R : Type} [DecidableEq R] (P : Programa T (Reg (Aux R))) (n : Nat)

theorem m_sq (v i p b q a d t u : Nat) :
    ok P n .sq v i p b q a d t u ↔ ok P n .sqback v i p 0 q a d (t+b) (u+b) := by
  induction b generalizing t u with
  | zero => anda
  | succ b ih =>
    rw [show t+(b+1)=t+1+b by omega, show u+(b+1)=u+1+b by omega, ← ih]
    refine Iff.trans (b:=ok P n .sqx v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .sqx1 v i p b q a d (t+1) u) (by anda) ?_
    anda

theorem m_sqback (v i p b q a d t u : Nat) :
    ok P n .sqback v i p b q a d t u ↔ ok P n .sqagain v i p (b+u) q a d t 0 := by
  induction u generalizing b with
  | zero => anda
  | succ u ih =>
    rw [show b+(u+1)=b+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .sqbackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_sq (v i p b q a d t : Nat) :
    ok P n .sq v i p b q a d t 0 ↔ ok P n .sqagain v i p b q a d (t+b) 0 := by
  rw [m_sq, m_sqback, Nat.zero_add, Nat.zero_add]

theorem m_sqnext (v i p b q a d t u : Nat) :
    ok P n .sqnext v i p b q a d t u ↔ ok P n .sqnextback v i p 0 (q+b) a d t (u+b) := by
  induction b generalizing q u with
  | zero => anda
  | succ b ih =>
    rw [show q+(b+1)=q+1+b by omega, show u+(b+1)=u+1+b by omega, ← ih]
    refine Iff.trans (b:=ok P n .sqnextx v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .sqnextx1 v i p b (q+1) a d t u) (by anda) ?_
    anda

theorem m_sqnextback (v i p b q a d t u : Nat) :
    ok P n .sqnextback v i p b q a d t u ↔ ok P n .sqagain v i p (b+u) q a d t 0 := by
  induction u generalizing b with
  | zero => anda
  | succ u ih =>
    rw [show b+(u+1)=b+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .sqnextbackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_sqnext (v i p b q a d t : Nat) :
    ok P n .sqnext v i p b q a d t 0 ↔ ok P n .sqagain v i p b (q+b) a d t 0 := by
  rw [m_sqnext, m_sqnextback, Nat.zero_add, Nat.zero_add]

theorem l_sq (v i p b q a d t : Nat) :
    ok P n .sqagain v i p b q a d t 0 ↔ ok P n .plus v i p b (q+t*b) a d 0 0 := by
  induction t generalizing q with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    anda
  | succ t ih =>
    rw [show q+(t+1)*b=q+b+t*b by rw [Nat.succ_mul]; omega, ← ih, ← c_sqnext]
    anda

theorem p_sq (v i p b q a d : Nat) :
    ok P n .sq v i p b q a d 0 0 ↔ ok P n .plus v i p b (q+b*b) a d 0 0 := by
  rw [c_sq, Nat.zero_add,l_sq]

theorem m_mul1 (v i p b q a d t u : Nat) :
    ok P n .mul1 v i p b q a d t u ↔ ok P n .mul1back v i p b 0 a d (t+q) (u+q) := by
  induction q generalizing t u with
  | zero => anda
  | succ q ih =>
    rw [show t+(q+1)=t+1+q by omega, show u+(q+1)=u+1+q by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul1x v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .mul1x1 v i p b q a d (t+1) u) (by anda) ?_
    anda

theorem m_mul1back (v i p b q a d t u : Nat) :
    ok P n .mul1back v i p b q a d t u ↔ ok P n .mul1again v i p b (q+u) a d t 0 := by
  induction u generalizing q with
  | zero => anda
  | succ u ih =>
    rw [show q+(u+1)=q+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul1backx v i p b q a d t u) (by anda) ?_
    anda

theorem c_mul1 (v i p b q a d t : Nat) :
    ok P n .mul1 v i p b q a d t 0 ↔ ok P n .mul1again v i p b q a d (t+q) 0 := by
  rw [m_mul1, m_mul1back, Nat.zero_add, Nat.zero_add]

theorem m_mul1next (v i p b q a d t u : Nat) :
    ok P n .mul1next v i p b q a d t u ↔ ok P n .mul1nextback v i 0 b q (a+p) d t (u+p) := by
  induction p generalizing a u with
  | zero => anda
  | succ p ih =>
    rw [show a+(p+1)=a+1+p by omega, show u+(p+1)=u+1+p by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul1nextx v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .mul1nextx1 v i p b q (a+1) d t u) (by anda) ?_
    anda

theorem m_mul1nextback (v i p b q a d t u : Nat) :
    ok P n .mul1nextback v i p b q a d t u ↔ ok P n .mul1again v i (p+u) b q a d t 0 := by
  induction u generalizing p with
  | zero => anda
  | succ u ih =>
    rw [show p+(u+1)=p+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul1nextbackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_mul1next (v i p b q a d t : Nat) :
    ok P n .mul1next v i p b q a d t 0 ↔ ok P n .mul1again v i p b q (a+p) d t 0 := by
  rw [m_mul1next, m_mul1nextback, Nat.zero_add, Nat.zero_add]

theorem l_mul1 (v i p b q a d t : Nat) :
    ok P n .mul1again v i p b q a d t 0 ↔ ok P n .mul2 v i p b q (a+t*p) d 0 0 := by
  induction t generalizing a with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    anda
  | succ t ih =>
    rw [show a+(t+1)*p=a+p+t*p by rw [Nat.succ_mul]; omega, ← ih, ← c_mul1next]
    anda

theorem p_mul1 (v i p b q a d : Nat) :
    ok P n .mul1 v i p b q a d 0 0 ↔ ok P n .mul2 v i p b q (a+q*p) d 0 0 := by
  rw [c_mul1, Nat.zero_add,l_mul1]

theorem m_mul2 (v i p b q a d t u : Nat) :
    ok P n .mul2 v i p b q a d t u ↔ ok P n .mul2back v i 0 b q a d (t+p) (u+p) := by
  induction p generalizing t u with
  | zero => anda
  | succ p ih =>
    rw [show t+(p+1)=t+1+p by omega, show u+(p+1)=u+1+p by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul2x v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .mul2x1 v i p b q a d (t+1) u) (by anda) ?_
    anda

theorem m_mul2back (v i p b q a d t u : Nat) :
    ok P n .mul2back v i p b q a d t u ↔ ok P n .mul2again v i (p+u) b q a d t 0 := by
  induction u generalizing p with
  | zero => anda
  | succ u ih =>
    rw [show p+(u+1)=p+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul2backx v i p b q a d t u) (by anda) ?_
    anda

theorem c_mul2 (v i p b q a d t : Nat) :
    ok P n .mul2 v i p b q a d t 0 ↔ ok P n .mul2again v i p b q a d (t+p) 0 := by
  rw [m_mul2, m_mul2back, Nat.zero_add, Nat.zero_add]

theorem m_mul2next (v i p b q a d t u : Nat) :
    ok P n .mul2next v i p b q a d t u ↔ ok P n .mul2nextback v i p b q 0 (d+a) t (u+a) := by
  induction a generalizing d u with
  | zero => anda
  | succ a ih =>
    rw [show d+(a+1)=d+1+a by omega, show u+(a+1)=u+1+a by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul2nextx v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .mul2nextx1 v i p b q a (d+1) t u) (by anda) ?_
    anda

theorem m_mul2nextback (v i p b q a d t u : Nat) :
    ok P n .mul2nextback v i p b q a d t u ↔ ok P n .mul2again v i p b q (a+u) d t 0 := by
  induction u generalizing a with
  | zero => anda
  | succ u ih =>
    rw [show a+(u+1)=a+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .mul2nextbackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_mul2next (v i p b q a d t : Nat) :
    ok P n .mul2next v i p b q a d t 0 ↔ ok P n .mul2again v i p b q a (d+a) t 0 := by
  rw [m_mul2next, m_mul2nextback, Nat.zero_add, Nat.zero_add]

theorem l_mul2 (v i p b q a d t : Nat) :
    ok P n .mul2again v i p b q a d t 0 ↔ ok P n .wipe v i p b q a (d+t*a) 0 0 := by
  induction t generalizing d with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    anda
  | succ t ih =>
    rw [show d+(t+1)*a=d+a+t*a by rw [Nat.succ_mul]; omega, ← ih, ← c_mul2next]
    anda

theorem p_mul2 (v i p b q a d : Nat) :
    ok P n .mul2 v i p b q a d 0 0 ↔ ok P n .wipe v i p b q a (d+p*a) 0 0 := by
  rw [c_mul2, Nat.zero_add,l_mul2]

theorem m_wipe (v i p b q a d t u : Nat) :
    ok P n .wipe v i p b q a d t u ↔ ok P n .cmp v i p b q 0 d t u := by
  induction a with
  | zero => anda
  | succ a ih =>
    rw [← ih]
    anda

theorem m_excess (v i p b q a d t u : Nat) :
    ok P n .excess v i p b q a d t u ↔ ok P n .restore v i p b q a 0 t u := by
  induction d with
  | zero => anda
  | succ d ih =>
    rw [← ih]
    anda

theorem m_restore (v i p b q a d t u : Nat) :
    ok P n .restore v i p b q a d t u ↔ ok P n .next (v+t) i p b q a d 0 u := by
  induction t generalizing v with
  | zero => anda
  | succ t ih =>
    rw [show v+(t+1)=v+1+t by omega, ← ih]
    refine Iff.trans (b:=ok P n .restorex v i p b q a d t u) (by anda) ?_
    anda

theorem m_done (v i p b q a d t u : Nat) :
    ok P n .done v i p b q a d t u ↔ ok P n .doneB v i p b q a d 0 u := by
  induction t with
  | zero => anda
  | succ t ih =>
    rw [← ih]
    anda

theorem m_doneB (v i p b q a d t u : Nat) :
    ok P n .doneB v i p b q a d t u ↔ ok P n .doneQ v i p 0 q a d t u := by
  induction b with
  | zero => anda
  | succ b ih =>
    rw [← ih]
    anda

theorem m_doneQ (v i p b q a d t u : Nat) :
    ok P n .doneQ v i p b q a d t u ↔ ok P n (.run P.inicio) v i p b 0 a d t u := by
  induction q with
  | zero => anda
  | succ q ih =>
    rw [← ih]
    anda

theorem m_update (v i p b q a d t u : Nat) :
    ok P n .update v i p b q a d t u ↔ ok P n .updateback v i p 0 q a d (t+b) (u+b) := by
  induction b generalizing t u with
  | zero => anda
  | succ b ih =>
    rw [show t+(b+1)=t+1+b by omega, show u+(b+1)=u+1+b by omega, ← ih]
    refine Iff.trans (b:=ok P n .updatex v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .updatex1 v i p b q a d (t+1) u) (by anda) ?_
    anda

theorem m_updateback (v i p b q a d t u : Nat) :
    ok P n .updateback v i p b q a d t u ↔ ok P n .updateagain v i p (b+u) q a d t 0 := by
  induction u generalizing b with
  | zero => anda
  | succ u ih =>
    rw [show b+(u+1)=b+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .updatebackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_update (v i p b q a d t : Nat) :
    ok P n .update v i p b q a d t 0 ↔ ok P n .updateagain v i p b q a d (t+b) 0 := by
  rw [m_update, m_updateback, Nat.zero_add, Nat.zero_add]

theorem m_updatenext (v i p b q a d t u : Nat) :
    ok P n .updatenext v i p b q a d t u ↔ ok P n .updatenextback v i p b 0 (a+q) d t (u+q) := by
  induction q generalizing a u with
  | zero => anda
  | succ q ih =>
    rw [show a+(q+1)=a+1+q by omega, show u+(q+1)=u+1+q by omega, ← ih]
    refine Iff.trans (b:=ok P n .updatenextx v i p b q a d t u) (by anda) ?_
    refine Iff.trans (b:=ok P n .updatenextx1 v i p b q (a+1) d t u) (by anda) ?_
    anda

theorem m_updatenextback (v i p b q a d t u : Nat) :
    ok P n .updatenextback v i p b q a d t u ↔ ok P n .updateagain v i p b (q+u) a d t 0 := by
  induction u generalizing q with
  | zero => anda
  | succ u ih =>
    rw [show q+(u+1)=q+1+u by omega, ← ih]
    refine Iff.trans (b:=ok P n .updatenextbackx v i p b q a d t u) (by anda) ?_
    anda

theorem c_updatenext (v i p b q a d t : Nat) :
    ok P n .updatenext v i p b q a d t 0 ↔ ok P n .updateagain v i p b q (a+q) d t 0 := by
  rw [m_updatenext, m_updatenextback, Nat.zero_add, Nat.zero_add]

theorem l_update (v i p b q a d t : Nat) :
    ok P n .updateagain v i p b q a d t 0 ↔ ok P n .dropB v i p b q (a+t*q) d 0 0 := by
  induction t generalizing a with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    anda
  | succ t ih =>
    rw [show a+(t+1)*q=a+q+t*q by rw [Nat.succ_mul]; omega, ← ih, ← c_updatenext]
    anda

theorem p_update (v i p b q a d : Nat) :
    ok P n .update v i p b q a d 0 0 ↔ ok P n .dropB v i p b q (a+b*q) d 0 0 := by
  rw [c_update, Nat.zero_add,l_update]

theorem m_dropB (v i p b q a d t u : Nat) :
    ok P n .dropB v i p b q a d t u ↔ ok P n .dropQ v i p 0 q a d t u := by
  induction b with
  | zero => anda
  | succ b ih =>
    rw [← ih]
    anda

theorem m_dropQ (v i p b q a d t u : Nat) :
    ok P n .dropQ v i p b q a d t u ↔ ok P n .change v i p b 0 a d t u := by
  induction q with
  | zero => anda
  | succ q ih =>
    rw [← ih]
    anda

theorem m_change (v i p b q a d t u : Nat) :
    ok P n .change v i p b q a d t u ↔ ok P n .sq v i p (b+a) q 0 d t u := by
  induction a generalizing b with
  | zero => anda
  | succ a ih =>
    rw [show b+(a+1)=b+1+a by omega, ← ih]
    refine Iff.trans (b:=ok P n .changex v i p b q a d t u) (by anda) ?_
    anda

theorem m_reset (v i p b q a d t u : Nat) :
    ok P n .reset v i p b q a d t u ↔ ok P n .resetQ v i p 0 q a d t u := by
  induction b with
  | zero => anda
  | succ b ih =>
    rw [← ih]
    anda

theorem m_resetQ (v i p b q a d t u : Nat) :
    ok P n .resetQ v i p b q a d t u ↔ ok P n .transfer v i p b 0 a d t u := by
  induction q with
  | zero => anda
  | succ q ih =>
    rw [← ih]
    anda

theorem m_transfer (v i p b q a d t u : Nat) :
    ok P n .transfer v i p b q a d t u ↔ ok P n .restart v 0 (p+i) b q a d t u := by
  induction i generalizing p with
  | zero => anda
  | succ i ih =>
    rw [show p+(i+1)=p+1+i by omega, ← ih]
    refine Iff.trans (b:=ok P n .transferx v i p b q a d t u) (by anda) ?_
    anda

#print axioms p_sq
#print axioms p_update
end E20.Par

