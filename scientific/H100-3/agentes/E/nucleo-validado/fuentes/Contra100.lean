import Bloques
namespace H22.Ensayo100
open H11.Bloques

theorem conservaBanda (s a k mask : Nat) (hm : mask<2^s) :
    (a+2^s*k) &&& mask=a &&& mask := by
  have h (x : Nat) : x &&& mask < 2^s := Nat.lt_of_le_of_lt Nat.and_le_right hm
  rw [←Nat.mod_eq_of_lt (h (a+2^s*k)), ←Nat.mod_eq_of_lt (h a)]
  rw [Nat.and_mod_two_pow,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left]

theorem conservaSitios (s r a k mask resto otros : Nat)
    (hb : mask<2^s) (hr : mask<2^r) (cabe : a+2^s*k<2^r) :
    ((a+2^s*k+2^r*resto) &&& (mask+2^r*otros)=0) ↔
      ((a+2^r*resto) &&& (mask+2^r*otros)=0) := by
  rw [separa _ _ _ _ _ cabe hr, separa _ _ _ _ _ (by omega) hr, conservaBanda _ _ _ _ hb]

theorem parFalso : let e:=501196
    let D:=2^22
    (e+(1+D))^2+e=((e+1)^2+e)+D*5196698 := by decide

theorem mutacionPareja (e p B : Nat) :
    (e+(p+B))^2+e=((e+p)^2+e)+B*(2*(e+p)+B) := by
  simp only [Nat.pow_two,Nat.two_mul,Nat.add_mul,Nat.mul_add]
  ac_rfl

#print axioms conservaSitios
#print axioms mutacionPareja
end H22.Ensayo100
