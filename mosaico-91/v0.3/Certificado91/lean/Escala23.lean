import Marca23
namespace E23.Escala
open E23.Sub Mosaico96.Enlace
variable {D a n J W U E S B A : Nat}

theorem base17 (ha : 17≤a) : 131072≤2^a ∧ K (2^a) n%131072=7 := by
  have h : 131072 ∣ 2^a := Nat.pow_dvd_pow 2 ha
  refine ⟨Nat.pow_le_pow_right (n:=2) (by decide) ha,?_⟩
  unfold K
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd h _)]

theorem banda (hd : 56≤D) (hn : 1≤n) :
    D^n+7≤K D n ∧ 8*K D n≤9*D^n := by
  cases n with
  | zero => omega
  | succ m =>
    induction m with
    | zero => simp only [K,unos,Nat.zero_add,Nat.pow_one,Nat.mul_zero,Nat.add_zero,Nat.mul_one];omega
    | succ m ih =>
      obtain ⟨hi,hj⟩ := ih (by omega)
      have recu : K D (m+1+1)+6*D=7+D*K D (m+1) := by
        unfold K
        rw [unos]
        grind
      have hi' := Nat.mul_le_mul_left D hi
      have hj' := Nat.mul_le_mul_left D hj
      rw [Nat.mul_add] at hi'
      rw [Nat.mul_left_comm, Nat.mul_left_comm D 9] at hj'
      rw [show D^(m+1+1)=D*D^(m+1) from Nat.pow_succ']
      omega

theorem proporciones (ha : J+7≤A) (hk : 8*A≤9*J) (hw : 2≤W)
    (hu : 8*(U+E)≤W) (hs : W≤S) (ht : 16*S≤17*W) (hb : J*W=B) :
    A≤B ∧ 4*(A*U+A*E)<B ∧ B≤(A-4)*S ∧ 4*(A*S)<5*B := by
  have a := Nat.mul_le_mul_left J hw
  have u := Nat.mul_le_mul_left A hu
  rw [Nat.mul_left_comm,Nat.mul_add] at u
  have k := Nat.mul_le_mul_right W hk
  rw [Nat.mul_assoc,Nat.mul_assoc 9] at k
  have s := Nat.mul_le_mul (show J≤A-4 by omega) hs
  have t := Nat.mul_le_mul_left A ht
  rw [Nat.mul_left_comm,Nat.mul_left_comm A 17] at t
  omega

theorem senales {O : Nat} (h : O%65536=49152) :
    O.testBit 14=true ∧ O.testBit 15=true := by
  have m : O%2^16=49152 := h
  have f := Nat.testBit_mod_two_pow O 16 14
  have g := Nat.testBit_mod_two_pow O 16 15
  rw [m,show Nat.testBit 49152 14=true by decide] at f
  rw [m,show Nat.testBit 49152 15=true by decide] at g
  exact ⟨by simpa using f.symm,by simpa using g.symm⟩

theorem producto {w : Nat} (a n : Nat) :
    (2^a)^n*2^w=2^(a*n+w) := by rw [Nat.pow_add,Nat.pow_mul]

#print axioms base17
#print axioms banda
#print axioms proporciones
#print axioms senales
#print axioms producto
end E23.Escala
