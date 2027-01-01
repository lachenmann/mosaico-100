import Fiel23
namespace E23.Mascara

def umbral (b L O : Nat) := 2^L+2^(b+1)-O
def franja (i j : Nat) := 2^i*(2^(j-i)-1)

variable {i j r L b O : Nat}

theorem tramo (h : i≤j) : franja i j+2^i=2^j := by
  unfold franja
  rw [← Nat.mul_add_one,Nat.sub_add_cancel (Nat.two_pow_pos _),← Nat.pow_add,Nat.add_sub_of_le h]

theorem tam (hb : b+1≤L) (ho : O<2^b) :
    2^L < umbral b L O ∧ umbral b L O ≤ 2^(L+1) := by
  have := Nat.pow_le_pow_right (n:=2) (by decide) hb
  unfold umbral
  rw [Nat.pow_succ] at *
  omega

theorem grande (hb : b+1≤L) (ho : O<2^b) (hr : umbral b L O < 2^r) : L<r :=
  (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_trans (tam hb ho).1 hr)

theorem descompone (hb : b+1≤L) (ho : O<2^b) (hr : umbral b L O<2^r) :
    2^r-umbral b L O = franja (L+1) r + (franja (b+1) L+O) ∧
    franja (b+1) L+O<2^L := by
  have h := tramo (show L+1≤r from grande hb ho hr)
  have g := tramo hb
  unfold umbral at *
  rw [Nat.pow_succ 2 L] at h
  rw [Nat.pow_succ 2 b] at g hr ⊢
  omega

theorem bits (hb : b+1≤L) (ho : O<2^b) (hr : umbral b L O<2^r) :
    (2^r-umbral b L O).testBit i =
    if i≤b then O.testBit i else decide (i<r ∧ i≠L) := by
  obtain ⟨h,e⟩ := descompone hb ho hr
  have g := grande hb ho hr
  have hl : franja (b+1) L+O<2^(L+1) := Nat.lt_of_lt_of_le e (Nat.pow_le_pow_right (by decide) (by omega))
  have h' : O<2^(b+1) := Nat.lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide) (by omega))
  rw [h]
  unfold franja at hl ⊢
  rw [Nat.testBit_two_pow_mul_add _ hl,Nat.testBit_two_pow_mul_add _ h',
      Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  by_cases p : i≤b
  · rw [ite_eq_left p,ite_eq_left (show i<L+1 by omega),ite_eq_left (show i<b+1 by omega)]
  rw [ite_eq_right p,ite_eq_right (show ¬i<b+1 by omega)]
  split
  · simp only [decide_eq_decide]; exact (show i-(b+1)<L-(b+1) ↔ i<r ∧ i≠L by omega)
  · simp only [decide_eq_decide]; exact (show i-(L+1)<r-(L+1) ↔ i<r ∧ i≠L by omega)

theorem recorta {x : Nat} (hb : b+1≤L) (ho : O<2^b) (hr : umbral b L O<2^r)
    (hx : x<2^(b+1)) :
    x &&& (2^r-umbral b L O) = x &&& O := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_and,bits hb ho hr]
  split
  · rfl
  · have hi : x<2^i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow hi]
    rfl

#print axioms tramo
#print axioms tam
#print axioms grande
#print axioms descompone
#print axioms bits
#print axioms recorta
end E23.Mascara
