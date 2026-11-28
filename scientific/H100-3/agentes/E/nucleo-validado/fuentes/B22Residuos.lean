import B22Indices

namespace H100.H22B
open H100.B4 H100.H2B

def RestoPos (valor modulo resto : Int) : Prop :=
  ∃ q margen : Int, 0<q ∧ 0<margen ∧ 0<resto ∧
    valor=modulo*q+resto ∧ margen=modulo-resto

theorem pasoR (c r : Int) (i : Nat) :
    R c r (i+2) = 2*c*R c r (i+1) - R c r i := by
  simp only [R,XS,YS,D]
  grind

theorem creceR (c r : Int) (hc : 2≤c) (hr : 2≤r) (i : Nat) :
    0<R c r i ∧ R c r i<R c r (i+1) := by
  induction i with
  | zero => simp [R,XS,YS]; omega
  | succ k ih =>
    have hp : 0<R c r (k+1) := by omega
    have hmul := Int.mul_le_mul_of_nonneg_right (show 2≤2*c by omega)
      (show 0≤R c r (k+1) by omega)
    rw [pasoR]
    omega

theorem supera (c r : Int) (i : Nat) (hc : 2≤c) (hr : 2≤r) (hi : 2≤i) :
    M c r < R c r i := by
  obtain ⟨k,hk⟩ : ∃ k : Nat,i=k+2 := ⟨i-2,by omega⟩
  subst i
  induction k with
  | zero =>
    have hp := Int.mul_pos (show 0<r by omega) (show 0<r by omega)
    simp [R,XS,YS,M,D]; grind
  | succ k ih =>
    have hg := (creceR c r hc hr (k+2)).2
    change M c r < R c r (k+2+1)
    have hh := ih (by omega)
    omega

theorem restoPos_iff (c r z : Int) (i : Nat) (hc : 2≤c) (hr : 2≤r) (hi : 2≤i)
    (lim : r^i<M c r) :
    RestoPos (R c r i) (M c r) z ↔ z=r^i := by
  have hp := Int.pow_pos (m:=i) (show 0<r by omega)
  have hsup := supera c r i hc hr hi
  constructor
  · rintro ⟨q,f,hq,hf,hz,eq,ef⟩
    apply (puerto_iff c r z i hp lim).mp
    exact ⟨q+1,1,f,by omega,by decide,hf,hz,by grind,ef⟩
  · rintro rfl
    obtain ⟨q,eq⟩ := reduccion c r i
    have hq := cociente_pos (show 0<R c r i-r^i by omega)
      (show 0<M c r by omega) (show R c r i-r^i=M c r*q by omega)
    exact ⟨q,M c r-r^i,hq,by omega,hp,by grind,rfl⟩

theorem lugar_iff (t P U V z : Int) (a b : Nat) (ha : 0<a)
    (ht : 2≤t) (hP : 0<P) (big : 4*(2:Int)^(a+2*b)≤2*t)
    (yp : P=F (2*t) (a+2*b)) (xx : X (t+P) (a+1)=U) (yy : Y (t+P) (a+1)=V) :
    RestoPos (U+(t-P)*V) (2*((2*t)*P)-1) z ↔ z=(2*t)^(a+1) := by
  let B := 2*t
  have hB : 2≤B := by dsimp [B]; omega
  have top := principal B (by omega) (a+2*b) big
  have mon := pot_mono B (by omega) a (a+2*b) (by omega)
  have mulLim := Int.mul_le_mul_of_nonneg_right
    (show B^a+1≤2*P by change P=F B _ at yp; omega) (show 0≤B by omega)
  have mm : M (t+P) B=2*(B*P)-1 := by unfold M; dsimp [B]; grind
  have rr : R (t+P) B (a+1)=U+(t-P)*V := by rw [R,xx,yy]; dsimp [B]; grind
  have lim : B^(a+1)<M (t+P) B := by rw [mm,Int.pow_succ]; grind
  change RestoPos _ (2*(B*P)-1) z ↔ z=B^(a+1)
  rw [←mm,←rr]
  exact restoPos_iff (t+P) B z (a+1) (by omega) hB (by omega) lim

theorem calendario_iff (m : Nat) (t w P z : Int) (hm : 2≤m)
    (ht : (2:Int)^m≤t) (h2 : 3≤t) (xx : X t m=w) (yy : Y t m=P) :
    RestoPos (w+(2-t)*P) (4*t-5) z ↔ z=(2:Int)^m := by
  have mm : M t 2=4*t-5 := by unfold M; grind
  have rr : R t 2 m=w+(2-t)*P := by rw [R,xx,yy]
  rw [←mm,←rr]
  exact restoPos_iff t 2 z m (by omega) (by decide) hm (by rw [mm]; omega)

#print axioms lugar_iff
#print axioms calendario_iff
end H100.H22B

