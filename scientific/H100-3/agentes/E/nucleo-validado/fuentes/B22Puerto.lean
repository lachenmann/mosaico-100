import B22Residuos

namespace H100.H22B
open H100.B4 H100.H2B

/-- Las diez hojas auxiliares conservadas de la indexación del ancla. -/
structure Ancla (A : Int) (m : Nat) (x y : Int) where
  u : Int
  v : Int
  C : Int
  s : Int
  z : Int
  h : Int
  i : Int
  j : Int
  q : Int
  r : Int
  dom : 0<u ∧ 0<v ∧ 0<C ∧ 0<s ∧ 0<z ∧ 0<h ∧ 0<i ∧ 0<j ∧ 0<q ∧ 0<r
  n1 : Norma A x y
  n2 : Norma A u v
  n3 : Norma C s z
  e4 : v=(y*y)*h
  e5 : C=A+u*i
  e6 : C=1+y*j
  e7 : z=y+u*q
  e8 : z=(m:Int)+y*r

theorem ancla_iff (A x y : Int) (m : Nat) (hm : 0<m) (hA : 2≤A)
    (hma : (m:Int)≤A) (hmy : (m:Int)≤y) (hx : 0<x) (hy : 0<y) :
    Nonempty (Ancla A m x y) ↔ X A m=x ∧ Y A m=y := by
  rw [←indice27_iff A x y m hA hma hx hy hm]
  constructor
  · rintro ⟨p⟩
    obtain ⟨u,v,C,s,z,h,i,j,q,r,dom,n1,n2,n3,e4,e5,e6,e7,e8⟩ := p
    unfold Norma at n1 n2 n3
    exact ⟨⟨u,v,C,s,z,h,i,j,q,r,y-(m:Int)+1,by omega,
      by grind,by grind,by grind,e4,e5,e6,e7,e8,rfl⟩⟩
  · rintro ⟨p⟩
    obtain ⟨u,v,C,s,z,h,i,j,q,r,f,dom,n1,n2,n3,e4,e5,e6,e7,e8,_⟩ := p
    exact ⟨⟨u,v,C,s,z,h,i,j,q,r,by omega,by unfold Norma; grind,
      by unfold Norma; grind,by unfold Norma; grind,e4,e5,e6,e7,e8⟩⟩

/-- Puerto posterior a los catorce comparadores del exterior. Se agrupan los
    cuantificadores auxiliares según las ecuaciones del generador. -/
def Puerto (a b : Nat) (J : Int) : Prop :=
  let m := a+2*b+1
  let n := a+1
  ∃ t h q0 w P x y U V T : Int,
    Guarda m t h q0 ∧ 0<w ∧ 0<P ∧ 0<x ∧ 0<y ∧ 0<U ∧ 0<V ∧
    Norma t w P ∧ Multiplo (m:Int) P ∧ Multiplo P y ∧
    Nonempty (Ancla (t+P) m x y) ∧ Norma (t+P) U V ∧ ResiduoIndice (m:Int) V n ∧
    0<x-V ∧ RestoPos (U+(t-P)*V) (2*((2*t)*P)-1) T ∧
    Redondea (2*t) P T ∧
    ∃ fac : Int, 0<fac ∧ RestoPos (w+(2-t)*P) (4*t-5) (J*fac)

theorem sumaCong {m t P : Int} (ht : Cong m t 1) (hp : Multiplo m P) :
    Cong m (t+P) 1 := by
  obtain ⟨k,hk⟩ := ht
  obtain ⟨q,_,eq⟩ := hp
  exact ⟨k+q,by grind⟩

theorem puerto_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J) :
    Puerto a b J ↔ a &&& b=0 ∧ J ∣ (2:Int)^(a+2*b+1) := by
  let m := a+2*b+1
  let n := a+1
  have hn : 2≤n := by dsimp [n]; omega
  have hnm : n≤m := by dsimp [n,m]; omega
  have hm : 2≤m := by omega
  constructor
  · rintro ⟨t,h,q0,w,P,x,y,U,V,T,g,hw,hP,hx,hy,hU,hV,n1,pm,yp,
      anc,n2,short,cut,lugar,red,fac,hfac,cal⟩
    obtain ⟨htpow,htm⟩ := guarda_correcta m (by omega) t h q0 g
    have ht1 := congruenciaGuarda m t h q0 (by omega) g
    have hmy : (m:Int)≤y := by
      obtain ⟨q,hq,eq⟩ := pm
      obtain ⟨r,hr,er⟩ := yp
      change P=(m:Int)*q at eq
      have h1 := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show (0:Int)≤m by omega)
      have h2 := Int.mul_le_mul_of_nonneg_left (show 1≤r by omega) (show 0≤P by omega)
      grind
    obtain ⟨ex,ey⟩ := (ancla_iff (t+P) x y m (by omega) (by omega)
      (by omega) hmy hx hy).mp anc
    have pm' : Multiplo (m:Int) P := pm
    obtain ⟨ew,ep⟩ := (primero_iff t w P m (by omega) (by omega) hw hP ht1).mp
      ⟨n1,pm',ey ▸ yp⟩
    obtain ⟨eu,ev⟩ := (corto_iff (t+P) U V n m hn hnm (by omega) (sumaCong ht1 pm') hU hV).mp
      ⟨n2,short,ex ▸ cut⟩
    have big : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
    have hh : P=F (2*t) (a+2*b) := ep.symm.trans (forbit t (a+2*b)).symm
    have eT := (lugar_iff t P U V T a b ha (by omega) hP big hh eu ev).mp lugar
    rw [eT,hh] at red
    have ecal := (calendario_iff m t w P (J*fac) hm htpow (by omega) ew ep).mp cal
    exact ⟨(redondea_iff t a b (by omega) big).mp red,⟨fac,ecal.symm⟩⟩
  · rintro ⟨bits,fac,ef⟩
    have ef' : (2:Int)^m=J*fac := ef
    have hfac := cociente_pos (Int.pow_pos (m:=m) (by decide : (0:Int)<2)) hJ ef'
    obtain ⟨t,h,q0,g⟩ := guarda_completa m (by omega)
    obtain ⟨htpow,htm⟩ := guarda_correcta m (by omega) t h q0 g
    have ht1 := congruenciaGuarda m t h q0 (by omega) g
    let P := Y t m
    let A := t+P
    have H1 := crecimiento t (by omega) m
    have hP : 0<P := by dsimp [P]; omega
    have hA : 2≤A := by dsimp [A]; omega
    have hmA : (m:Int)≤A := by dsimp [A]; omega
    have H2 := crecimiento A hA m
    have H3 := crecimiento A hA n
    obtain ⟨n1,pm,yp⟩ := (primero_iff t (X t m) P m (by omega) (by omega) H1.1 hP ht1).mpr ⟨rfl,rfl⟩
    have anc := (ancla_iff A (X A m) (Y A m) m (by omega) hA hmA H2.2 H2.1 (by omega)).mpr ⟨rfl,rfl⟩
    obtain ⟨n2,short,cut⟩ := (corto_iff A (X A n) (Y A n) n m hn hnm hmA (sumaCong ht1 pm)
      H3.1 (by omega)).mpr ⟨rfl,rfl⟩
    have big : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
    have hh : P=F (2*t) (a+2*b) := (forbit t (a+2*b)).symm
    let T := (2*t)^n
    have lugar := (lugar_iff t P (X A n) (Y A n) T a b ha (by omega) hP big hh rfl rfl).mpr rfl
    have red := (redondea_iff t a b (by omega) big).mpr bits
    rw [← hh] at red
    have cal := (calendario_iff m t (X t m) P (J*fac) hm htpow (by omega) rfl rfl).mpr ef'.symm
    exact ⟨t,h,q0,X t m,P,X A m,Y A m,X A n,Y A n,T,g,H1.1,hP,H2.1,by omega,H3.1,
      by omega,n1,pm,yp,anc,n2,short,cut,lugar,red,fac,hfac,cal⟩

#print axioms ancla_iff
#print axioms puerto_iff
end H100.H22B
