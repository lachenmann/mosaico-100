import Std
namespace E25.Arrastre
abbrev radix : Nat := 8388608
abbrev centro (r : Nat) := 524288*r

def pref (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pref a n + radix^n*a n

def Expansion (v : Nat) (a : Nat → Nat) := ∀ n, ∃ t, v=pref a n+radix^n*t
def cifra (v i : Nat) := (v/radix^i)%radix

variable {v i : Nat} {a : Nat → Nat}

theorem lee (h : Expansion v a) (b : pref a i < radix^i) : cifra v i = a i%radix := by
  obtain ⟨t,e⟩ := h (i+1)
  rw [pref,Nat.pow_succ,Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add] at e
  unfold cifra
  rw [e,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0<radix)),
     Nat.div_eq_of_lt b,Nat.zero_add,Nat.add_mul_mod_self_left]

theorem normal (h : Expansion v a) (b : ∀ j, a j<radix) (j : Nat) :
    cifra v j = a j := by
  have aux (n : Nat) : pref a n < radix^n := by
    induction n with
    | zero => simp [pref]
    | succ n ih =>
      have e := Nat.mul_le_mul_left (radix^n) (show a n+1≤radix from b n)
      rw [Nat.mul_add,Nat.mul_one] at e
      rw [pref,Nat.pow_succ]
      omega
  rw [lee h (aux j),Nat.mod_eq_of_lt (b j)]

theorem cota (h : ∀ j, a j≤42402024) (n : Nat) : pref a n < 6*radix^n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have e := Nat.mul_le_mul_left (radix^n) (show a n+6 ≤ 6*radix by
      have := h n; unfold radix; omega)
    rw [Nat.mul_add,Nat.mul_left_comm (radix^n) 6] at e
    rw [pref,Nat.pow_succ]
    omega

theorem protege (h : ∀ j, a j≤42402024) (b : a i≤4444236) :
    pref a (i+1) < radix^(i+1) := by
  have e := Nat.mul_le_mul_left (radix^i) (show a i+6≤radix by unfold radix;omega)
  rw [Nat.mul_add] at e
  have := cota h i
  rw [pref,Nat.pow_succ]
  omega

theorem bloques {u v : Nat} (k : Nat) :
    (u &&& v)/2^k = (u/2^k &&& v/2^k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_div_two_pow,Nat.testBit_and]

theorem separa (u v i : Nat) :
    cifra (u &&& v) i = (cifra u i &&& cifra v i) := by
  unfold cifra
  rw [show radix=2^23 by decide,← Nat.pow_mul,bloques,Nat.and_mod_two_pow]

theorem cero {u : Nat} (h : ∀ i, cifra u i = 0) : u=0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let i := j/23
  have hj : j%23+23*i=j := Nat.mod_add_div j 23
  have hh := congrArg (fun v : Nat => v.testBit (j%23)) (h i)
  unfold cifra at hh
  rw [show radix=2^23 by decide,← Nat.pow_mul] at hh
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hj,
    decide_eq_true (show j%23<23 by omega),Bool.true_and] at hh
  simpa using hh

theorem descompone (u v : Nat) :
    (u &&& v)=0 ↔ ∀ i, (cifra u i &&& cifra v i)=0 := by
  simp only [← separa]
  exact ⟨fun h i => by simp [h,cifra],cero⟩

theorem recorte (x k : Nat) :
    (x &&& 8*(2^k-1))=0 ↔ (x/8)%2^k=0 := by
  have bm := Nat.and_mod_two_pow (a:=x) (b:=8*(2^k-1)) (n:=3)
  have bd := bloques (u:=x) (v:=8*(2^k-1)) 3
  rw [show 2^(3:Nat)=8 by decide] at bm bd
  rw [Nat.mul_mod_right,Nat.and_zero] at bm
  rw [Nat.mul_div_cancel_left _ (by decide : 0<8),Nat.and_two_pow_sub_one_eq_mod] at bd
  omega

theorem leeGrande (x : Nat) :
    ((x%radix) &&& 8388600)=0 ↔ (x/8)%1048576=0 := by
  have h := recorte (x%radix) 20
  rw [show 2^(20:Nat)=1048576 by decide,show 8*(1048576-1)=8388600 by decide] at h
  rw [h]
  unfold radix
  omega

theorem leeChica (x : Nat) :
    ((x%radix) &&& 8)=0 ↔ (x/8)%2=0 := by
  have h := recorte (x%radix) 1
  rw [show 2^(1:Nat)=2 by decide,show 8*(2-1)=8 by decide] at h
  rw [h]
  unfold radix
  omega

#print axioms lee
#print axioms normal
#print axioms cota
#print axioms protege
#print axioms descompone
#print axioms leeGrande
#print axioms leeChica
end E25.Arrastre
