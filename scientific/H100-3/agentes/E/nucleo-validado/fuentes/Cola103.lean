import B2Corte

namespace H23.Cola
open H100.H2B

private theorem crece {B : Int} (hB : 2≤B) (n : Nat) :
    0<F B n ∧ F B n≤F B (n+1) := by
  induction n with
  | zero => simp [F]; omega
  | succ k ih =>
    have h : 2*F B (k+1)≤B*F B (k+1) :=
      Int.mul_le_mul_of_nonneg_right hB (by omega)
    change 0<F B (k+1) ∧ F B (k+1)≤B*F B (k+1)-F B k
    omega

private theorem acota {B : Int} (hB : 2≤B) (n : Nat) :
    F B n≤B^n ∧ (2≤n → F B n<B^n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [F]
    | succ k => cases k with
      | zero => simp [F,Int.pow_succ]
      | succ k =>
        have h := Int.mul_le_mul_of_nonneg_left (ih (k+1) (by omega)).1 (by omega : 0≤B)
        have p := (crece hB k).1
        change F B (k+2)≤B^(k+2) ∧ (2≤k+2 → F B (k+2)<B^(k+2))
        rw [F,Int.pow_succ]
        rw [Int.mul_comm (B^(k+1)) B]
        omega

def Signo (b : Nat) (z : Int) (estricto : Prop) : Prop :=
  (b%2=0 → z≤0 ∧ (estricto → z<0)) ∧
  (b%2=1 → 0≤z ∧ (estricto → 0<z))

theorem signo {B : Int} (hB : 2≤B) (a b : Nat) :
    Signo b (error B (a+2*b) a) (2≤a) := by
  induction a generalizing b with
  | zero => simp [Signo,error_cero]
  | succ a outer =>
    induction b with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,error,diagonal,Int.mul_one]
      have h := acota hB (a+1)
      constructor
      · intro _
        refine ⟨Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega),?_⟩
        intro ha
        exact Int.mul_neg_of_pos_of_neg (by omega) (by have := h.2 ha; omega)
      · omega
    | succ b inner =>
      have f := outer (b+1)
      have g := inner
      change Signo (b+1) (error B ((a+1)+2*(b+1)) (a+1)) (2≤a+1)
      rw [show (a+1)+2*(b+1)=(a+1+2*b)+2 by omega,error_paso]
      rw [show a+1+2*b+1=a+2*(b+1) by omega]
      constructor
      · intro ev
        obtain ⟨hf,_⟩ := f.1 ev
        obtain ⟨hg,hs⟩ := g.2 (by omega)
        have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤B) hf
        exact ⟨by omega,by intro ha; have := hs ha; omega⟩
      · intro od
        obtain ⟨hf,_⟩ := f.2 od
        obtain ⟨hg,hs⟩ := g.1 (by omega)
        have := Int.mul_nonneg (by omega : 0≤B) hf
        exact ⟨by omega,by intro ha; have := hs ha; omega⟩

theorem positivo {B : Int} (hB : 2≤B) {a b : Nat} (ha : 2≤a) (hb : b%2=1) :
    0<F B (a+2*b)-B^a*corte B (a+2*b) a := by
  have h := ((signo hB a b).2 hb).2 ha
  unfold error at h
  apply Classical.byContradiction
  intro h'
  have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤B)
    (show F B (a+2*b)-B^a*corte B (a+2*b) a≤0 by omega)
  omega

#print axioms positivo
end H23.Cola
