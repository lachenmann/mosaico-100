import B22Ahorros

namespace H100.H22B
open H100.B4 H100.H2B

theorem evitaMedio (t : Int) (a b : Nat) (ht : 0<t)
    (big : 4*(2:Int)^(a+2*b)≤2*t) (j : Int) :
    2*((2*t)*(F (2*t) (a+2*b))-(2*t)^(a+1)*j) ≠ (2*t)^(a+1) := by
  let B := 2*t
  let P := F B (a+2*b)
  let T := B^(a+1)
  let q := corte B (a+2*b) a
  have hB : 0<B := by dsimp [B]; omega
  have hT : 0<T := Int.pow_pos hB
  have bounds : -T<2*(B*P-T*q) ∧ 2*(B*P-T*q)<T := by
    dsimp only [T]; rw [Int.pow_succ]
    exact escala B P (B^a) q hB (redondeo B hB (a+2*b) a big)
  change 2*(B*P-T*j) ≠ T
  intro empate
  by_cases h : q≤j
  · have H := Int.mul_le_mul_of_nonneg_left h (show 0≤T by omega)
    omega
  · have H := Int.mul_le_mul_of_nonneg_left (show j+1≤q by omega) (show 0≤T by omega)
    grind

/-- La fase anterior al redondeo ya determina el coeficiente y la escala. -/
theorem identidades (a b : Nat) (ha : 0<a) (t h q T w P x y U V : Int)
    (g : Guarda (a+2*b+1) t h q) (hw : 0<w) (hP : 0<P) (hx : 0<x)
    (hy : 0<y) (hU : 0<U) (hV : 0<V)
    (n1 : Norma t w P) (pm : Multiplo ((a+2*b+1:Nat):Int) P)
    (yp : Multiplo P y) (anc : Nonempty (Ancla (t+P) (a+2*b+1) x y))
    (n2 : Norma (t+P) U V) (short : ResiduoIndice ((a+2*b+1:Nat):Int) V ((a+1:Nat):Int))
    (cut : 0<x-V) (lugar : RestoPos (U+(t-P)*V) (2*((2*t)*P)-1) T) :
    P=F (2*t) (a+2*b) ∧ T=(2*t)^(a+1) ∧ 4*(2:Int)^(a+2*b)≤2*t := by
  let m := a+2*b+1
  let n := a+1
  have hn : 2≤n := by dsimp [n]; omega
  have hnm : n≤m := by dsimp [n,m]; omega
  have hm : 2≤m := by omega
  obtain ⟨htpow,htm⟩ := guarda_correcta m (by omega) t h q g
  have ht1 := congruenciaGuarda m t h q (by omega) g
  have big : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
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
  exact ⟨hh,(lugar_iff t P U V T a b ha (by omega) hP big hh eu ev).mp lugar,big⟩

def moduloD (t P : Int) := D (t+P) - (t-P)*(t-P)

theorem moduloD_eq (t P : Int) : moduloD t P=(4*t)*P-1 := by
  unfold moduloD D; grind

theorem margenDesplazado (T s t P lo hi : Int) (hT : 0<T) (hs : 0<s) (hhi : 0<hi)
    (elo : T*(4*s-1)-moduloD t P=lo) (ehi : 2*T-lo=hi) :
    0<2*((2*t)*P)-1-T := by
  have hh := Int.mul_nonneg (show 0≤4*s-4 by omega) (show 0≤T by omega)
  rw [moduloD_eq] at elo
  grind

#print axioms evitaMedio
end H100.H22B
