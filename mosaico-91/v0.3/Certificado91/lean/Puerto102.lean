import Puerto103
import Paridad116
import Cola103
import Ecuaciones102

namespace H23.Puerto
open H100.H22B H100.B4 H100.H2B

private theorem margenPar {a b : Nat} (hb : b%2=0) (t P T s lo hi : Int)
    (ht : 0<t) (ep : P=F (2*t) (a+2*b)) (et : T=(2*t)^(a+1))
    (big : 4*(2:Int)^(a+2*b)≤2*t) (pl : 0<lo) (ph : 0<hi)
    (el : T*(4*s-1)-moduloD t P=lo) (eh : 2*T-lo=hi) : hi<T := by
  let B := 2*t
  let q := corte B (a+2*b) a
  have hB : 0<B := by dsimp [B];omega
  have hT : 0<T := et ▸ Int.pow_pos hB
  have proximo : -T<2*(B*P-T*q) ∧ 2*(B*P-T*q)<T := by
    rw [et,Int.pow_succ,ep]
    exact escala B _ (B^a) q hB (redondeo B hB (a+2*b) a big)
  have noMedio := evitaMedio t a b ht big (2*s-1)
  rw [←ep,←et] at noMedio
  rw [moduloD_eq] at el
  have eqlo : lo=T-2*(B*P-T*(2*s-1))+1 := by dsimp [B];grind
  have r : -T<2*(B*P-T*(2*s-1)) ∧ 2*(B*P-T*(2*s-1))<T := by
    change 2*(B*P-T*(2*s-1))≠T at noMedio
    omega
  have same := unico_proximo T (B*P) q (2*s-1) hT proximo r
  have nonpos := ((Cola.signo (B:=B) (by dsimp [B];omega) a b).1 hb).1
  unfold error at nonpos
  change B*(F B (a+2*b)-B^a*q)≤0 at nonpos
  change P=F B (a+2*b) at ep
  rw [←ep] at nonpos
  have tr : B*P-T*q=B*(P-B^a*q) := by rw [et,Int.pow_succ];change B*P-B^a*B*q=_;grind
  rw [←same] at eqlo
  omega

private theorem proyecta {a b : Nat} {J : Int} (hj : 0<J) {d : Datos29}
    (hd : Literal102 a b J d) : ∃ d, Literal117 a b J d := by
  obtain ⟨dom,eqs⟩ := hd
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
  let T := J*d.z23
  have hT := Int.mul_pos hj p23
  let v := {d with z27 := T+d.z28, z28 := d.z27}
  refine ⟨v,?_,?_⟩
  · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,Int.add_pos hT p28,p27⟩
  · exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,
           by dsimp [v,T]; grind,by dsimp [v,T]; omega⟩

private theorem levanta {a b : Nat} {J : Int} (ha : 0<a) (hb : b%2=0) (hj : 0<J)
    {d : Datos29} (hd : Literal117 a b J d) : ∃ d, Literal102 a b J d := by
  obtain ⟨p,t,grande⟩ := datos117 ha hj hd
  obtain ⟨dom,eqs⟩ := hd
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := dom
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := eqs
  have h := margenPar hb d.z0 d.z4 (J*d.z23) d.z26 d.z27 d.z28 p0 p t grande p27 p28 e17 e18
  let v := {d with z27 := d.z28, z28 := J*d.z23-d.z28}
  refine ⟨v,?_,?_⟩
  · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p28,by dsimp [v];omega⟩
  · exact ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,by dsimp [v];grind,rfl⟩

theorem reflejado_sonido (a b : Nat) (J : Int) (ha : 0<a) (hJ : 1<J)
    (lim : J≤((a+1:Nat):Int)) :
    (∃ d, Literal102 a b J d) → a &&& b=0 ∧ ∃ k : Nat,J=(2:Int)^k := by
  rintro ⟨d,h⟩
  exact ((transporte117 H22.Certificado117.equivalencia a b J).trans
    (literal119_sinPar a b J ha hJ lim)).mp (proyecta (by omega) h)

theorem reflejado_completo (a b : Nat) (J : Int) (ha : 2≤a) (hb : b%2=0)
    (hJ : 1<J) (lim : J≤((a+1:Nat):Int)) :
    a &&& b=0 ∧ (∃ k : Nat,J=(2:Int)^k) → ∃ d, Literal102 a b J d := by
  intro h
  obtain ⟨d,hd⟩ := ((transporte117 H22.Certificado117.equivalencia a b J).trans
    (literal119_sinPar a b J (by omega) hJ lim)).mpr h
  exact levanta (by omega) hb (by omega) hd

end H23.Puerto
