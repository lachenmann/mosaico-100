import B2Nucleo

namespace H100.H22B
open H100.B4 H100.H2B

def Norma (a x y : Int) : Prop := x*x = 1 + D a*(y*y)
def Multiplo (d x : Int) : Prop := ∃ q : Int, 0<q ∧ x=d*q
def ResiduoIndice (m V n : Int) : Prop := ∃ q : Int, 0<q ∧ V=n+m*q

theorem normal (a : Int) (i : Nat) : Norma a (X a i) (Y a i) := by
  have h := norma a i
  unfold Norma
  grind

theorem indicePos {a x y : Int} (ha : 2≤a) (hx : 0<x) (hy : 0<y)
    (h : Norma a x y) : ∃ i : Nat, 0<i ∧ X a i=x ∧ Y a i=y := by
  obtain ⟨i,xi,yi⟩ := clasifica a ha x y hx (by omega) (by unfold Norma at h; grind)
  refine ⟨i,?_,xi,yi⟩
  apply Classical.byContradiction
  intro he
  have : i=0 := by omega
  simp [this] at yi
  omega

theorem congruenciaGuarda (m : Nat) (t v h : Int) (hm : 0<m) (g : Guarda m t v h) :
    Cong (m:Int) t 1 := by
  obtain ⟨ht,hv,_,hn,_⟩ := g
  obtain ⟨i,hx,_⟩ := clasifica ((m:Int)+1) (by omega) t v ht (by omega) (by omega)
  have H := (c_base (show Cong (m:Int) ((m:Int)+1) 1 from ⟨1,by grind⟩) i).1
  rwa [hx,(base_uno i).1] at H

theorem posMulCong {m x : Int} (hm : 0<m) (hx : 0<x) (h : Cong m x 0) :
    Multiplo m x := by
  obtain ⟨q,hq⟩ := h
  have he : x=m*q := by omega
  exact ⟨q,cociente_pos hx hm he,he⟩

theorem primero_iff (t w P : Int) (m : Nat) (hm : 0<m) (ht : 2≤t)
    (hw : 0<w) (hP : 0<P) (ht1 : Cong (m:Int) t 1) :
    Norma t w P ∧ Multiplo (m:Int) P ∧ Multiplo P (Y (t+P) m) ↔
      X t m=w ∧ Y t m=P := by
  have cambio : Cong P (t+P) t := ⟨1,by grind⟩
  have hyc := (c_base cambio m).2
  constructor
  · rintro ⟨hn,⟨q,hq,eq⟩,⟨r,hr,er⟩⟩
    obtain ⟨d,hd,xd,yd⟩ := indicePos ht hw hP hn
    have hd1 := (c_base ht1 d).2
    rw [yd,(base_uno d).2] at hd1
    obtain ⟨s,hs⟩ := hd1
    have hmd : m ∣ d := Int.ofNat_dvd.mp ⟨q-s,by grind⟩
    have hc : Cong (Y t d) (Y t m) 0 := by
      rw [yd]
      exact c_trans (c_symm hyc) ⟨r,by omega⟩
    obtain ⟨k,hk⟩ := indice_divide t ht d m hd hc
    have he := Nat.dvd_antisymm hmd (show d ∣ m from ⟨k,hk⟩)
    simpa [he] using And.intro xd yd
  · rintro ⟨hX,hY⟩
    have H := (c_base ht1 m).2
    rw [hY,(base_uno m).2] at H
    obtain ⟨s,hs⟩ := H
    have hA : 2≤t+P := by omega
    have posY := (crecimiento (t+P) hA m).2
    rw [hY] at hyc
    obtain ⟨r,hr⟩ := hyc
    exact ⟨hX ▸ hY ▸ normal t m,
      posMulCong (by omega) hP ⟨s+1,by grind⟩,
      posMulCong hP (by omega) ⟨r+1,by grind⟩⟩

theorem mayorXY (a : Int) (ha : 2≤a) (i : Nat) : Y a i < X a i := by
  cases i with
  | zero => simp
  | succ k =>
    obtain ⟨hx,hy⟩ := crecimiento a ha k
    have hD : a≤D a := by
      have := Int.mul_nonneg (show 0≤a by omega) (show 0≤a-2 by omega)
      unfold D; grind
    have h1 := Int.mul_le_mul_of_nonneg_right hD (show 0≤Y a k by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right ha (show 0≤X a k by omega)
    rw [YS,XS]; omega

theorem corto_iff (A U V : Int) (n m : Nat) (hn : 2≤n) (hnm : n≤m)
    (hA : (m:Int)≤A) (hA1 : Cong (m:Int) A 1) (hU : 0<U) (hV : 0<V) :
    Norma A U V ∧ ResiduoIndice m V n ∧ 0<X A m - V ↔ X A n=U ∧ Y A n=V := by
  have hA2 : 2≤A := by omega
  constructor
  · rintro ⟨hN,⟨q,hq,eq⟩,hcut⟩
    obtain ⟨i,hi,xi,yi⟩ := indicePos hA2 hU hV hN
    have him : i≤m := by
      apply Classical.byContradiction
      intro hneg
      have hh := monoY A hA2 (show m+1≤i by omega)
      have hy := (crecimiento A hA2 m).2
      have hprod := Int.mul_nonneg (show 0≤A by omega) (show 0≤Y A m by omega)
      rw [YS,yi] at hh
      omega
    have hmod := (c_base hA1 i).2
    rw [yi,(base_uno i).2] at hmod
    obtain ⟨s,es⟩ := hmod
    have hshift : Cong (m:Int) ((i:Int)-1) ((n:Int)-1) := ⟨q-s,by grind⟩
    have he := c_intervalo (by omega) (by omega) (by omega) (by omega) hshift
    have eqi : n=i := by omega
    simpa [eqi] using And.intro xi yi
  · rintro ⟨hx,hy⟩
    have hmod := (c_base hA1 n).2
    rw [hy,(base_uno n).2] at hmod
    obtain ⟨q,eq⟩ := hmod
    have h2 := monoY A hA2 hn
    have ys2 : Y A 2=2*A := by simp [YS,XS]; grind
    have hvm := monoY A hA2 hnm
    have hxy := mayorXY A hA2 m
    exact ⟨hx ▸ hy ▸ normal A n,⟨q,cociente_pos (show 0<V-(n:Int) by omega)
      (show (0:Int)<m by omega) (by omega),eq⟩,by omega⟩

#print axioms primero_iff
#print axioms corto_iff
end H100.H22B

