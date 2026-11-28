import B2Pell
import EXP01

namespace H100.H2B

open H100.B4 H100.EXP01

def F (B : Int) : Nat → Int
  | 0 => 1
  | 1 => B
  | n+2 => B*F B (n+1)-F B n

def corte (B : Int) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | 1, 0 => B
  | 1, 1 => 1
  | 1, _+2 => 0
  | n+2, 0 => F B (n+2)
  | n+2, k+1 => corte B (n+1) k - corte B n (k+1)

theorem corte_cero (B : Int) (n : Nat) : corte B n 0=F B n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem soporte (B : Int) (n a : Nat) (h : n<a) : corte B n a=0 := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => cases a <;> simp_all [corte]
    | succ n =>
      cases n with
      | zero =>
        obtain ⟨j,rfl⟩ : ∃ j, a=j+2 := ⟨a-2,by omega⟩
        rfl
      | succ k =>
        cases a with
        | zero => omega
        | succ a =>
          change corte B (k+1) a-corte B k (a+1)=0
          rw [ih (k+1) (by omega) a (by omega), ih k (by omega) (a+1) (by omega)]
          decide

theorem diagonal (B : Int) (n : Nat) : corte B n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      change corte B (k+1) (k+1)-corte B k (k+2)=1
      rw [ih,soporte B k (k+2) (by omega)]
      decide

theorem coef_fuera (n k : Nat) (h : n<k) : coef n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [coef]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [coef,ih k (by omega),ih (k+1) (by omega)]

theorem coef_diag (n : Nat) : coef n n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coef,ih,coef_fuera n (n+1) (by omega)]

theorem fpar (t : Int) (b : Nat) : F (2*t) (2*b)%2=1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show 2*(b+1)=2*b+2 by omega]
    change (2*t*F (2*t) (2*b+1)-F (2*t) (2*b))%2=1
    have h : 2*t*F (2*t) (2*b+1) = 2*(t*F (2*t) (2*b+1)) := by grind
    rw [h]; omega

theorem corte_paridad (t : Int) (a b : Nat) :
    corte (2*t) (a+2*b) a % 2 = ((coef (a+b) a % 2 : Nat):Int) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_add,corte_cero,coef_cero,Nat.reduceMod,Int.natCast_one]
    exact fpar t b
  | succ a outer =>
    induction b with
    | zero => simp [diagonal,coef_diag]
    | succ b inner =>
      have h1 := outer (b+1)
      have h2 := inner
      have e : (a+1)+2*(b+1)=((a+1)+2*b)+2 := by omega
      rw [e]
      rw [corte]
      rw [show a.succ+2*b+1=a+2*(b+1) by omega]
      rw [show a.succ+(b+1)=(a+b+1)+1 by omega,coef]
      rw [show a+b+1=a+(b+1) by omega]
      rw [show a.succ+b=a+(b+1) by omega] at h2
      omega

theorem forbit (t : Int) (n : Nat) : F (2*t) n = Y t (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [F,YS]
    | succ n =>
      cases n with
      | zero => simp [F,YS,XS]; grind
      | succ k =>
        rw [F,ih (k+1) (by omega),ih k (by omega)]
        simp only [YS,XS,D]
        grind

def error (B : Int) (n k : Nat) := B*(F B n-B^k*corte B n k)

theorem error_cero (B : Int) (n : Nat) : error B n 0=0 := by simp [error,corte_cero]

theorem error_paso (B : Int) (n k : Nat) :
    error B (n+2) (k+1) = B*error B (n+1) k-error B n (k+1) := by
  simp only [error,F,corte,Int.pow_succ]
  grind

theorem cota_error (B : Int) (hB : 0<B) (n k : Nat) :
    -((2:Int)^n*B^k) ≤ error B n k ∧ error B n k ≤ (2:Int)^n*B^k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases k with
    | zero =>
      rw [error_cero,Int.pow_zero,Int.mul_one]
      have := Int.pow_pos (m:=n) (show (0:Int)<2 by decide)
      omega
    | succ k =>
      cases n with
      | zero =>
        have hp := Int.pow_pos (m:=k) hB
        have h := Int.mul_le_mul_of_nonneg_right (show 1≤B^k by omega) (show 0≤B by omega)
        simp only [error,F,corte,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_zero,
          Int.sub_zero,Int.mul_one]
        grind
      | succ n =>
        cases n with
        | zero =>
          cases k with
          | zero => simp [error,F,corte,Int.pow_succ]; omega
          | succ k =>
            have hp := Int.pow_pos (m:=k) hB
            have hh := Int.mul_nonneg (show 0≤B by omega) (show 0≤B by omega)
            have h := Int.mul_le_mul_of_nonneg_right (show 1≤B^k by omega) hh
            simp only [error,F,corte,Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_zero,
              Int.sub_zero]
            grind
        | succ j =>
          rw [error_paso]
          have h1 := ih (j+1) (by omega) k
          have h2 := ih j (by omega) (k+1)
          have lo := Int.mul_le_mul_of_nonneg_left h1.1 (show 0≤B by omega)
          have up := Int.mul_le_mul_of_nonneg_left h1.2 (show 0≤B by omega)
          have hpos := Int.mul_nonneg (Int.pow_nonneg (m:=j) (show (0:Int)≤2 by decide))
            (Int.pow_nonneg (m:=k+1) (show 0≤B by omega))
          simp only [Int.pow_succ] at lo up h2 hpos ⊢
          grind

theorem redondeo (B : Int) (hB : 0<B) (n k : Nat) (grande : 4*(2:Int)^n ≤ B) :
    -(B^k)<2*(F B n-B^k*corte B n k) ∧ 2*(F B n-B^k*corte B n k)<B^k := by
  have ⟨hl,hr⟩ := cota_error B hB n k
  unfold error at hl hr
  have hp := Int.pow_pos (m:=k) hB
  have hc := Int.mul_le_mul_of_nonneg_right grande (Int.le_of_lt hp)
  constructor
  · apply Classical.byContradiction; intro bad
    have hd := Int.mul_le_mul_of_nonneg_left (show 2*(F B n-B^k*corte B n k) ≤ -(B^k) by omega)
      (Int.le_of_lt hB)
    have hn := Int.mul_pos hB hp
    grind
  · apply Classical.byContradiction; intro bad
    have hd := Int.mul_le_mul_of_nonneg_left (show B^k ≤ 2*(F B n-B^k*corte B n k) by omega)
      (Int.le_of_lt hB)
    have hn := Int.mul_pos hB hp
    grind

theorem principal (B : Int) (hB : 0<B) (n : Nat) (grande : 4*(2:Int)^n ≤ B) :
    B^n<2*F B n := by
  have h := (redondeo B hB n n grande).1
  rw [diagonal,Int.mul_one] at h
  omega

#print axioms corte_paridad
#print axioms forbit
#print axioms redondeo
#print axioms principal

end H100.H2B
