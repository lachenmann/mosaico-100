import B4
import Marco

namespace H22.Calendario
open H100.B4

theorem deDivisor (J : Int) (n : Nat) (hJ : 0<J)
    (h : J ∣ (2:Int)^n) : ∃ k : Nat, J=(2:Int)^k := by
  obtain ⟨q,hq⟩ := h
  have pp := Int.pow_pos (m:=n) (by decide : (0:Int)<2)
  have pos : 0<q := by
    by_cases hn : 0<q
    · exact hn
    · have hh := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hJ) (show q≤0 by omega)
      omega
  have hh : ((J.toNat*q.toNat:Nat):Int)=((2^n:Nat):Int) := by
    simpa [Int.toNat_of_nonneg (Int.le_of_lt hJ), Int.toNat_of_nonneg (Int.le_of_lt pos)] using hq.symm
  obtain ⟨k,hk⟩ := H11.Calendario.factorDeDos n J.toNat q.toNat (by omega)
  exact ⟨k, by simpa [Int.toNat_of_nonneg (Int.le_of_lt hJ)] using congrArg (fun z : Nat => (z:Int)) hk⟩

theorem sonido (J t v c : Int) (n : Nat) (hJ : 0<J) (hv : J∣v)
    (eq : t*t=1+c*(v*v)) (ht : J∣(2*t)^n) : ∃ k : Nat, J=(2:Int)^k := by
  obtain ⟨u,hu⟩ := hv
  have inv : Cong J (t*t) 1 := ⟨c*v*u, by grind⟩
  have invn := c_pot inv n
  rw [Int.mul_pow,Int.one_pow] at invn
  obtain ⟨q,hq⟩ := ht
  have hz : Cong J (t^n*2^n) 0 := ⟨q, by rw [Int.mul_pow] at hq; grind⟩
  obtain ⟨r,hr⟩ := c_cancela invn hz
  exact deDivisor J n hJ ⟨r,by omega⟩

theorem completo (J t : Int) (n : Nat) (hn : J≤(n:Int))
    (hk : ∃ k : Nat, J=(2:Int)^k) : J∣(2*t)^n := by
  obtain ⟨k,rfl⟩ := hk
  have c : ((2^k:Nat):Int)=(2:Int)^k := by simp
  obtain ⟨q,hq⟩ := H2.Mosaico.cubreMaster k n (by omega)
  have eq := congrArg (fun z : Nat => (z:Int)) hq
  simp only [Int.natCast_pow,Int.natCast_mul,show ((2:Nat):Int)=(2:Int) by decide] at eq
  exact ⟨(q:Int)*t^n,by rw [Int.mul_pow,eq]; grind⟩

#print axioms sonido
#print axioms completo
end H22.Calendario
