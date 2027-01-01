import Eqs117

namespace H100.H22B
open H100.B4 H100.H2B

def BaseFija117 (a u : Int) := (a-1)*(u*u-1)-1

def Fija117 (a : Int) (m : Nat) (x y : Int) : Prop :=
  ∃ u v s z h q r : Int,
    (0<u ∧ 0<v ∧ 0<s ∧ 0<z ∧ 0<h ∧ 0<q ∧ 0<r) ∧
    Norma a x y ∧ Norma a u v ∧ Norma (BaseFija117 a u) s z ∧
    v=(y*y)*h ∧ z=y+u*q ∧ z=(m:Int)+y*r

theorem coef_eq117 (a u v : Int) (norma : Norma a u v) :
    D (BaseFija117 a u)=coef117 a v := by
  have h : u*u-1=(a*a-1)*(v*v) := by unfold Norma D at norma; omega
  unfold D BaseFija117 coef117 factor117
  rw [h]
  grind

def EquivPuntos117 : Prop :=
  ∀ (a x y : Int) (m : Nat), 0<m → 2≤a → (m:Int)≤a → (m:Int)≤y → 0<x → 0<y →
    (Fija117 a m x y ↔ Nonempty (Ancla a m x y))

private theorem multiplo_cota {m v q : Int} (hm : 0<m) (hq : 0<q) (eq : v=m*q) : m≤v := by
  have c := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (Int.le_of_lt hm)
  simpa [eq] using c

theorem transporte117 (equiv : EquivPuntos117) (a b : Nat) (J : Int) :
    (∃ d, Literal117 a b J d) ↔ ∃ d, Literal119 a b J d := by
  let m := a+2*b+1
  have hm : 0<m := Nat.succ_pos _
  have hmi : (0:Int)<m := by exact_mod_cast hm
  constructor
  · rintro ⟨d,p,e⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := p
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e11,e12,e13,e14,e15,e16,e17,e18⟩ := e
    have hP := multiplo_cota hmi p5 e3
    have hy := multiplo_cota p4 p8 e5
    have fijo : Fija117 (d.z0+d.z4) m d.z6 d.z7 := by
      refine ⟨d.z9,d.z10,d.z12,d.z13,d.z14,d.z17,d.z18,⟨p9,p10,p12,p13,p14,p17,p18⟩,e4,e6,?_,e8,by simpa only [Int.add_comm] using e11,e12⟩
      unfold Norma
      rw [coef_eq117 _ _ _ e6]
      exact e7
    obtain ⟨w⟩ := (equiv _ _ _ m hm (by omega) (by omega) (by omega) p6 p7).mp fijo
    obtain ⟨u,v,C,s,z,h,i,j,q,r,dom,n1,n2,n3,f,ci,cj,zq,zr⟩ := w
    obtain ⟨pu,pv,pc,ps,pz,ph,pi,pj,pq,pr⟩ := dom
    let d' := {d with z9 := u, z10 := v, z11 := C, z12 := s, z13 := z, z14 := h, z15 := i, z16 := j, z17 := q, z18 := r}
    refine ⟨d',?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,pu,pv,pc,ps,pz,ph,pi,pj,pq,pr,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩
    · exact ⟨e0,e1,e2,e3,n1,e5,n2,n3,f,ci,cj,by simpa only [d',Int.add_comm] using zq,zr,e13,e14,e15,e16,e17,e18⟩
  · rintro ⟨d,p,e⟩
    obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩ := p
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18⟩ := e
    have hP := multiplo_cota hmi p5 e3
    have hy := multiplo_cota p4 p8 e5
    have anc : Nonempty (Ancla (d.z0+d.z4) m d.z6 d.z7) :=
      ⟨⟨d.z9,d.z10,d.z11,d.z12,d.z13,d.z14,d.z15,d.z16,d.z17,d.z18,
        ⟨p9,p10,p11,p12,p13,p14,p15,p16,p17,p18⟩,e4,e6,e7,e8,e9,e10,
        by simpa only [Int.add_comm] using e11,e12⟩⟩
    obtain ⟨u,v,s,z,h,q,r,dom,n1,n2,n3,f,zq,zr⟩ :=
      (equiv _ _ _ m hm (by omega) (by omega) (by omega) p6 p7).mpr anc
    obtain ⟨pu,pv,ps,pz,ph,pq,pr⟩ := dom
    let d' := {d with z9 := u, z10 := v, z12 := s, z13 := z, z14 := h, z17 := q, z18 := r}
    refine ⟨d',?_,?_⟩
    · exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,pu,pv,p11,ps,pz,ph,p15,p16,pq,pr,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28⟩
    · unfold Norma at n3
      rw [coef_eq117 _ _ _ n2] at n3
      exact ⟨e0,e1,e2,e3,n1,e5,n2,n3,f,by simpa only [d',Int.add_comm] using zq,zr,e13,e14,e15,e16,e17,e18⟩

#print axioms transporte117
end H100.H22B
