import B22Puerto

namespace H100.H22B
open H100.B4 H100.H2B

def GuardaNueva (m : Nat) (J t h q : Int) : Prop :=
  0<q ∧ Guarda m t h (J*q)

theorem guardaDoble (m k : Nat) (hm : 0<m) :
    ∃ t v h : Int, GuardaNueva m ((2:Int)^k) t v h := by
  induction k with
  | zero =>
    obtain ⟨t,v,h,g⟩ := guarda_completa m hm
    exact ⟨t,v,h,g.2.2.1,by simpa using g⟩
  | succ k ih =>
    obtain ⟨t,v,h,hp,ht,hv,hq,hn,he⟩ := ih
    let c := D ((m:Int)+1)
    change t*t=c*v*v+1 at hn
    have htt := Int.mul_pos ht ht
    have htv := Int.mul_pos ht hv
    have hth := Int.mul_pos ht hp
    have hk := Int.pow_pos (m:=k+1) (by decide : (0:Int)<2)
    have hn' : (2*(t*t)-1)*(2*(t*t)-1)=c*(2*(t*v))*(2*(t*v))+1 := by
      have zz := congrArg (fun z : Int => (4*(t*t))*z) hn
      grind
    refine ⟨2*(t*t)-1,2*(t*v),t*h,hth,by omega,by omega,Int.mul_pos hk hth,hn',?_⟩
    rw [he,Int.pow_succ]; grind

theorem guardaNueva_completa (m : Nat) (J : Int) (hm : 0<m) (hk : ∃ k : Nat,J=(2:Int)^k) :
    ∃ t v h : Int, GuardaNueva m J t v h := by
  obtain ⟨k,rfl⟩ := hk
  exact guardaDoble m k hm

def Tronco (a b : Nat) (t T : Int) : Prop :=
  let m := a+2*b+1
  let n := a+1
  ∃ w P x y U V : Int,
    0<w ∧ 0<P ∧ 0<x ∧ 0<y ∧ 0<U ∧ 0<V ∧
    Norma t w P ∧ Multiplo (m:Int) P ∧ Multiplo P y ∧
    Nonempty (Ancla (t+P) m x y) ∧ Norma (t+P) U V ∧ ResiduoIndice (m:Int) V n ∧
    0<x-V ∧ RestoPos (U+(t-P)*V) (2*((2*t)*P)-1) T ∧ Redondea (2*t) P T

theorem tronco_iff (a b : Nat) (ha : 0<a) (t h q T : Int) (g : Guarda (a+2*b+1) t h q) :
    Tronco a b t T ↔ a &&& b=0 ∧ T=(2*t)^(a+1) := by
  let m := a+2*b+1
  let n := a+1
  have hn : 2≤n := by dsimp [n]; omega
  have hnm : n≤m := by dsimp [n,m]; omega
  have hm : 2≤m := by omega
  obtain ⟨htpow,htm⟩ := guarda_correcta m (by omega) t h q g
  have ht1 := congruenciaGuarda m t h q (by omega) g
  have big : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
  constructor
  · rintro ⟨w,P,x,y,U,V,hw,hP,hx,hy,hU,hV,n1,pm,yp,anc,n2,short,cut,lugar,red⟩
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
    obtain ⟨_,ep⟩ := (primero_iff t w P m (by omega) (by omega) hw hP ht1).mp
      ⟨n1,pm',ey ▸ yp⟩
    obtain ⟨eu,ev⟩ := (corto_iff (t+P) U V n m hn hnm (by omega) (sumaCong ht1 pm') hU hV).mp
      ⟨n2,short,ex ▸ cut⟩
    have hh : P=F (2*t) (a+2*b) := ep.symm.trans (forbit t (a+2*b)).symm
    have eT := (lugar_iff t P U V T a b ha (by omega) hP big hh eu ev).mp lugar
    rw [eT,hh] at red
    exact ⟨(redondea_iff t a b (by omega) big).mp red,eT⟩
  · rintro ⟨bits,rfl⟩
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
    have hh : P=F (2*t) (a+2*b) := (forbit t (a+2*b)).symm
    have lugar := (lugar_iff t P (X A n) (Y A n) ((2*t)^n) a b ha (by omega) hP
      big hh rfl rfl).mpr rfl
    have red := (redondea_iff t a b (by omega) big).mpr bits
    rw [← hh] at red
    exact ⟨X t m,P,X A m,Y A m,X A n,Y A n,H1.1,hP,H2.1,by omega,H3.1,
      by omega,n1,pm,yp,anc,n2,short,cut,lugar,red⟩

def PuertoNuevo (a b : Nat) (J : Int) : Prop :=
  ∃ t h q f : Int, GuardaNueva (a+2*b+1) J t h q ∧ 0<f ∧ Tronco a b t (J*f)

#print axioms guardaNueva_completa
#print axioms tronco_iff
end H100.H22B
