import Std

namespace H11.Bloques

def empaca (b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (x,y)::xs =>
    let (u,v) := empaca b xs
    (x+b*u,y+b*v)

theorem separa (w x y u v : Nat) (hx : x<2^w) (hy : y<2^w) :
    ((x+2^w*u) &&& (y+2^w*v))=0 ↔ (x &&& y)=0 ∧ (u &&& v)=0 := by
  let a := x+2^w*u
  let b := y+2^w*v
  let z := a &&& b
  have hp := Nat.two_pow_pos w
  have low : z%(2^w) = x &&& y := by
    change (a &&& b)%(2^w) = _
    rw [Nat.and_mod_two_pow]
    simp only [a,b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have high : z/(2^w)=u &&& v := by
    change (a &&& b)/(2^w)=_
    rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
    simp only [a,b,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.zero_add]
  change z=0 ↔ _
  constructor
  · intro h
    rw [←low,←high,h]
    simp
  · rintro ⟨h1,h2⟩
    have e := Nat.mod_add_div z (2^w)
    simpa [low,high,h1,h2] using e.symm

theorem todas (w : Nat) (xs : List (Nat × Nat))
    (rango : ∀ p ∈ xs, p.1<2^w ∧ p.2<2^w) :
    ((empaca (2^w) xs).1 &&& (empaca (2^w) xs).2)=0 ↔
    ∀ p ∈ xs, (p.1 &&& p.2)=0 := by
  induction xs with
  | nil => simp [empaca]
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨hx,hy⟩ := rango (x,y) (by simp)
    have range' : ∀ p ∈ xs, p.1<2^w ∧ p.2<2^w := fun p h => rango p (by simp [h])
    change ((x+2^w*(empaca (2^w) xs).1) &&& (y+2^w*(empaca (2^w) xs).2))=0 ↔ _
    rw [separa _ _ _ _ _ hx hy,ih range']
    simp

def geometrica (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1+b*geometrica b n

theorem banda (b n : Nat) (h : 0<b) :
    (b-1)*geometrica b n + 1=b^n := by
  induction n with
  | zero => simp [geometrica]
  | succ n ih =>
    rw [geometrica,Nat.mul_add,Nat.mul_one,Nat.pow_succ,←ih,Nat.add_mul,Nat.one_mul]
    have e : (b-1)*(b*geometrica b n) = (b-1)*geometrica b n*b := by ac_rfl
    rw [e]
    omega

theorem bandaUnica (b n s : Nat) (h : 1<b) (hs : (b-1)*s=b^n-1) :
    s=geometrica b n := by
  have e := banda b n (by omega)
  apply Nat.mul_left_cancel (show 0<b-1 by omega)
  omega

theorem suficientes (d : Nat) : d+1 ≤ 2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.two_pow_succ]; omega

theorem filas (b n : Nat) (pos : 0<b) : n≤geometrica b n := by
  induction n with
  | zero => simp [geometrica]
  | succ n ih =>
    have le := Nat.mul_le_mul_right (geometrica b n) (show 1≤b by omega)
    simp only [Nat.one_mul] at le
    rw [geometrica]
    omega

theorem calendarioCompleto (d h L P : Nat)
    (alto : 2^d*geometrica (2^(d+1)) h ≤ P) :
    (2^(d+1))^h ∣ 2^(L+P+1) := by
  have f := filas (2^(d+1)) h (Nat.two_pow_pos _)
  have le := Nat.mul_le_mul (suficientes d) f
  have n : (d+1)*h ≤ L+P+1 := by omega
  refine ⟨2^(L+P+1-(d+1)*h), ?_⟩
  rw [←Nat.pow_mul,←Nat.pow_add]
  congr 1
  omega

#print axioms todas
#print axioms bandaUnica
#print axioms calendarioCompleto
end H11.Bloques
