import Std
namespace H11.Guardas

theorem complemento (w M K : Nat) (hm : M<2^w) (hk : K<2^w) :
    M &&& (2^w-1-K)=0 ↔ M &&& K=M := by
  have es : 2^w-1-K=2^w-(K+1) := by omega
  rw [es]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i<w
    · have he := congrArg (fun v : Nat => v.testBit i) h
      simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_succ hk,Nat.zero_testBit,
        decide_eq_true hi,Bool.true_and] at he
      cases hx : M.testBit i <;> cases hy : K.testBit i <;> simp_all
    · have pow := Nat.pow_le_pow_right (by decide : 0<2) (show w≤i by omega)
      have no := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm pow)
      simp [no]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have he := congrArg (fun v : Nat => v.testBit i) h
    simp only [Nat.testBit_and] at he
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_succ hk,Nat.zero_testBit]
    cases hx : M.testBit i <;> cases hy : K.testBit i <;> simp_all

theorem cero (w x : Nat) (hx : x<2^w) : x &&& (2^w-1)=0 ↔ x=0 := by
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow hx]

theorem unBit (d x : Nat) : x &&& 2^d=0 ↔ x.testBit d=false := by
  constructor
  · intro eq
    have hb := congrArg (fun v : Nat => v.testBit d) eq
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using hb
  · intro hb
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : d=i <;> simp_all [Nat.testBit_and]

theorem bitAlto (d x : Nat) (hx : x<2^(d+1)) : x &&& (2^d)=0 ↔ x<2^d := by
  rw [unBit]
  constructor
  · intro h
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have small : x/2^d<2 := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ] using hx)
    have mod' := Nat.mod_eq_of_lt small
    have hz : x/2^d=0 := by simp only [mod'] at h; simp at h; omega
    have pos := Nat.two_pow_pos d
    have eq := Nat.mod_add_div x (2^d)
    have bound := Nat.mod_lt x pos
    rw [hz,Nat.mul_zero,Nat.add_zero] at eq
    omega
  · exact Nat.testBit_lt_two_pow

#print axioms complemento
#print axioms bitAlto
end H11.Guardas
