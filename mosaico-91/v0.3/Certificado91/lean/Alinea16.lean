import Std

/-! Alineamiento local del selector de la etapa 15, incluido el acarreo
que cae en la posición adicional N. La máscara se especifica por sus bits. -/
namespace E16.Selector

private theorem apagado {a mask r i : Nat}
    (h : (a % 2^r) &&& mask = 0) (hi : i<r)
    (hm : mask.testBit i = true) : a.testBit i = false := by
  have e := congrArg (fun t : Nat => t.testBit i) h
  simp [Nat.testBit_and,Nat.testBit_mod_two_pow,hi,hm] at e
  exact e

private theorem marca {b s Y V : Nat}
    (hy : 4*Y < 2^b) (low : 2^b ≤ V) (high : 4*V < 5*2^b) :
    (Y+2^s*V).testBit (s+b) = true := by
  have hp := Nat.two_pow_pos s
  have h1 := Nat.mul_le_mul_left (2^s) low
  have h2 := Nat.mul_lt_mul_of_pos_left high hp
  rw [←Nat.mul_assoc, Nat.mul_comm (2^s) 4, Nat.mul_assoc, ←Nat.mul_assoc (2^s) 5,
    Nat.mul_comm (2^s) 5,Nat.mul_assoc] at h2
  have h3 := Nat.le_mul_of_pos_left (2^b) hp
  have eq : (Y+2^s*V)/2^(s+b)=1 := by
    rw [Nat.pow_add]
    apply Nat.div_eq_of_lt_le <;> omega
  rw [Nat.testBit_eq_decide_div_mod_eq,eq]
  decide

private theorem salta {b s V Y : Nat} (hy : 4*Y < 2^b) (hs : b≤s) :
    (Y+2^s*V)/2^s=V := by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) hs
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (by omega),Nat.zero_add]

theorem alinea {b L r s Y V Z mask : Nat}
    (hb : 17 ≤ b) (hl : 2*b+1<L) (hr : L<r) (hs : s<r)
    (hy : 4*Y < 2^b) (low : 2^b ≤ V) (high : 4*V < 5*2^b)
    (hv : V%8=3 ∨ V%8=5) (tag : V.testBit 16 = true)
    (hz : Z % 65536 = 0)
    (maskHigh : ∀ i, b<i → i<r → i≠L → mask.testBit i=true)
    (mask14 : mask.testBit 14=true) (mask15 : mask.testBit 15=true)
    (actual : ((Y+2^s*V)%2^r) &&& mask=0)
    (sig : ((Z+(Y+2^s*V)/2^r)%2^r) &&& mask=0) : s=0 := by
  by_cases cero : s=0
  · exact cero
  exfalso
  by_cases poco : s+b < L
  · have h := apagado actual (i:=s+b) (by omega)
      (maskHigh _ (by omega) (by omega) (by omega))
    rw [marca hy low high] at h
    contradiction
  have hq := salta (V:=V) hy (show b≤s by omega)
  by_cases libre : s=L
  · subst s
    by_cases grande : L+3≤r
    · have h1 := apagado actual (i:=1+L) (by omega)
        (maskHigh _ (by omega) (by omega) (by omega))
      have h2 := apagado actual (i:=2+L) (by omega)
        (maskHigh _ (by omega) (by omega) (by omega))
      rw [Nat.testBit_add,hq,Nat.testBit_eq_decide_div_mod_eq] at h1 h2
      simp at h1 h2
      omega
    rw [Nat.testBit_eq_decide_div_mod_eq] at tag
    simp at tag
    rcases (show r=L+1 ∨ r=L+2 by omega) with h|h
    · have h1 := apagado sig (i:=15) (by omega) mask15
      rw [h,Nat.pow_add,← Nat.div_div_eq_div_mul,hq,Nat.testBit_eq_decide_div_mod_eq] at h1
      simp at h1
      omega
    · have h2 := apagado sig (i:=14) (by omega) mask14
      rw [h,Nat.pow_add,← Nat.div_div_eq_div_mul,hq,Nat.testBit_eq_decide_div_mod_eq] at h2
      simp at h2
      omega
  · have h := apagado actual hs (maskHigh _ (by omega) hs libre)
    rw [Nat.testBit_eq_decide_div_mod_eq,hq] at h
    simp at h
    omega

#print axioms alinea
end E16.Selector
