import Puerto102

/-!
Necessity of the even parameter in S2 P5, for the actual MOSAICO-100
arithmetic port. Uses the original H100-3 modules from the frozen build.
The argument uses the strict recurrence sign (Cola103), avoiding a second
formalization of the explicit formula for binomial coefficients.
-/

namespace Mosaico97
open H23.Puerto H100.H22B H100.H2B H100.B4

/-- The reflected margins force an even cut.  This also works when b = 0. -/
theorem paridad_margenes {a b : Nat} {B Y T z u : Int}
    (ha : 2 ≤ a) (hB : 2 ≤ B)
    (grande : 4*(2:Int)^(a+2*b) ≤ B)
    (hY : Y = F B (a+2*b)) (hT : T = B^(a+1))
    (hz : 2*(B*Y)-1-(4*u-3)*T = z) (hlo : 0 < z) (hhi : z < T) :
    b % 2 = 0 := by
  let q := corte B (a+2*b) a
  have hp : 0 < B := by omega
  have ht : 0 < T := hT ▸ Int.pow_pos hp
  have hq : -T < 2*(B*Y-T*q) ∧ 2*(B*Y-T*q) < T := by
    rw [hY, hT, Int.pow_succ]
    exact escala B _ (B^a) q hp (redondeo B hp (a+2*b) a grande)
  have hm : z = T + 2*(B*Y - T*(2*u-1)) - 1 := by grind
  have hnear : -T < 2*(B*Y-T*(2*u-1)) ∧ 2*(B*Y-T*(2*u-1)) < T := by
    omega
  have heq := unico_proximo T (B*Y) q (2*u-1) ht hq hnear
  rw [← heq] at hm
  have hnonpos : B*Y-T*q ≤ 0 := by omega
  by_cases hb : b % 2 = 0
  · exact hb
  have hpos := H23.Cola.positivo hB ha (show b%2 = 1 by omega)
  have hscaled := Int.mul_pos hp hpos
  have hid : B*Y-T*q = B*(F B (a+2*b) - B^a*corte B (a+2*b) a) := by
    rw [hY, hT, Int.pow_succ]
    dsimp [q]
    grind
  rw [hid] at hnonpos
  omega

/-- Preserve all coordinates needed for the index and scale identities.
    The wider historical margin pair is (T + z28, z27). -/
private theorem datos102 {a b : Nat} {J : Int} {d : Datos29}
    (ha : 0 < a) (hj : 0 < J) (hd : Literal102 a b J d) :
    d.z4 = F (2*d.z0) (a+2*b) ∧ J*d.z23 = (2*d.z0)^(a+1) ∧
    4*(2:Int)^(a+2*b) ≤ 2*d.z0 := by
  let v := {d with z27 := J*d.z23 + d.z28, z28 := d.z27}
  have hv : Literal117 a b J v := by
    obtain ⟨dom, eqs⟩ := hd
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,
            p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16⟩ := eqs
    refine ⟨⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,
             p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,Int.add_pos (Int.mul_pos hj p23) p28,p27⟩,
            e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,?_,?_⟩
    · dsimp [v]
      grind
    · dsimp [v]
      omega
  exact datos117 (d := v) ha hj hv

/-- E12–E28 force parity for every positive J, already without J ≤ a+1. -/
theorem paridad_puerto {a b : Nat} {J : Int} {d : Datos29}
    (ha : 2 ≤ a) (hj : 0 < J) (hd : Literal102 a b J d) :
    b % 2 = 0 := by
  obtain ⟨hY, hT, grande⟩ := datos102 (by omega) hj hd
  obtain ⟨dom, eqs⟩ := hd
  obtain ⟨p0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p27,p28⟩ := dom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hz,hr⟩ := eqs
  rw [moduloD_eq] at hz
  apply paridad_margenes (u := d.z26) ha (by omega) grande hY hT _ p27 (by omega)
  grind

/-- S2 P5 together with the two original one-sided terminal theorems. -/
theorem puerto_iff_par (a b : Nat) (J : Int)
    (ha : 2 ≤ a) (hj : 1 < J) (lim : J ≤ ((a+1 : Nat) : Int)) :
    (∃ d, Literal102 a b J d) ↔
    b % 2 = 0 ∧ a &&& b = 0 ∧ ∃ k : Nat, J = (2:Int)^k := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨paridad_puerto ha (by omega) hd,
      reflejado_sonido a b J (by omega) hj lim ⟨d, hd⟩⟩
  · rintro ⟨hb, h⟩
    exact reflejado_completo a b J ha hb hj lim h

/-- The packed low word C in MOSAICO-97 is even. The higher blocks
    are immaterial, so no sign or size hypotheses on L or C are needed. -/
theorem paridad_transporte {a b : Nat} {J C L : Int} {d : Datos29}
    (ha : 2 ≤ a) (hj : 1 < J) (lim : J ≤ ((a+1 : Nat) : Int))
    (hd : Literal102 a b J d) (hpack : (b : Int) = C + J * L) :
    C % 2 = 0 := by
  obtain ⟨hb, _, k, hk⟩ := (puerto_iff_par a b J ha hj lim).mp ⟨d, hd⟩
  cases k with
  | zero => rw [Int.pow_zero] at hk; omega
  | succ k =>
    rw [hk, Int.pow_succ, Int.mul_comm ((2:Int)^k) 2, Int.mul_assoc] at hpack
    omega

#print axioms paridad_transporte
#print axioms paridad_margenes
#print axioms paridad_puerto
#print axioms puerto_iff_par
end Mosaico97
