import B4

namespace H100.H2B

open H100.B4

structure Indice27 (a : Int) (n : Nat) (w y : Int) where
  u : Int
  v : Int
  b : Int
  s : Int
  t : Int
  h : Int
  i : Int
  j : Int
  q : Int
  r : Int
  f : Int
  dom : 0<u ∧ 0<v ∧ 0<b ∧ 0<s ∧ 0<t ∧ 0<h ∧ 0<i ∧ 0<j ∧ 0<q ∧ 0<r ∧ 0<f
  e1 : w*w = D a*y*y+1
  e2 : u*u = D a*v*v+1
  e3 : s*s = D b*t*t+1
  e4 : v = y*y*h
  e5 : b = a+u*i
  e6 : b = 1+y*j
  e7 : t = y+u*q
  e8 : t = (n:Int)+y*r
  e9 : f = y-(n:Int)+1

theorem cota_doble (a : Int) (ha : 2≤a) (j : Nat) :
    2*((j+2:Nat):Int) ≤ Y a (j+2) := by
  induction j with
  | zero => simp [YS, XS]; omega
  | succ j ih =>
    have hg := crecimiento a ha (j+2)
    have hm := Int.mul_le_mul_of_nonneg_right ha (show 0≤Y a (j+2) by omega)
    change _ ≤ Y a ((j+2)+1)
    rw [YS]
    omega

theorem indice27_correcto (a w y : Int) (n : Nat) (ha : 2≤a) (han : (n:Int)≤a)
    (hw : 0<w) (hy : 0<y) (hn : 0<n) (p : Indice27 a n w y) : X a n=w ∧ Y a n=y := by
  have dom := p.dom
  obtain ⟨d,xd,yd⟩ := clasifica a ha w y hw (by omega) (by have := p.e1; omega)
  have hd : 0<d := by
    by_cases he : d=0
    · subst d; simp at yd; omega
    omega
  by_cases h1 : y=1
  · have hY : Y a 1=1 := by simp [YS]
    have he := unicoY a ha (yd.trans (h1.trans hY.symm))
    have hf := p.e9
    have hnd : n=d := by omega
    simpa [hnd] using And.intro xd yd
  have hd2 : 2≤d := by
    by_cases he : d=1
    · subst d; simp [YS] at yd; omega
    omega
  have hdhalf : 2*(d:Int)≤y := by
    obtain ⟨j,hj⟩ : ∃ j : Nat, d=j+2 := ⟨d-2,by omega⟩
    subst d
    have := cota_doble a ha j
    omega
  have hnhalf : 2*(n:Int)≤y := by
    have h2 := monoY a ha hd2
    have h22 : Y a 2=2*a := by simp [YS, XS]; grind
    omega
  obtain ⟨m,xm,ym⟩ := clasifica a ha p.u p.v (by omega) (by omega) (by have := p.e2; omega)
  have hb : 2≤p.b := by
    have := p.e5; have := Int.mul_pos (show 0<p.u by omega) (show 0<p.i by omega); omega
  obtain ⟨k,_,yk⟩ := clasifica p.b hb p.s p.t (by omega) (by omega) (by have := p.e3; omega)
  have hm : 0<m := by
    by_cases he : m=0
    · subst m; simp at ym; omega
    omega
  have he4 := p.e4
  have hdiv := indice_cuadratico a ha d m hd (by rw [yd,ym]; exact ⟨p.h,by grind⟩)
  rw [yd] at hdiv
  have hb1 : Cong p.u p.b a := ⟨p.i,p.e5⟩
  have hb2 : Cong y p.b 1 := ⟨p.j,p.e6⟩
  have haY := (c_base hb1 k).2
  have hiY := (c_base hb2 k).2
  rw [yk] at haY hiY
  rw [(base_uno k).2] at hiY
  have hya : Cong p.u y (Y a k) := c_trans (c_symm ⟨p.q,p.e7⟩) haY
  have hnk : Cong y (n:Int) (k:Int) := c_trans (c_symm ⟨p.r,p.e8⟩) hiY
  obtain ⟨r,hr,hki,hkr⟩ := pliega a m hm k
  rw [xm] at hkr
  have hs := s_trans (Or.inl hya) hkr
  have hym := monoY a ha hr
  rw [ym] at hym
  have hyr := crecimiento a ha r
  have hyy := Int.mul_le_mul_of_nonneg_left (show 2≤y by omega) (show 0≤y by omega)
  have hv := Int.mul_le_mul_of_nonneg_left (show 1≤p.h by omega)
    (Int.mul_nonneg (show 0≤y by omega) (by omega : 0≤y))
  have hbound := separa a p.u p.v y ha (by omega) hy (by grind) p.e2
  have hval : y=Y a r := by
    rcases hs with h | h
    · exact c_intervalo (by omega) (by omega) (by omega) (by omega) h
    · have hz : Cong p.u (y+Y a r) 0 := by obtain ⟨q,hq⟩ := h; exact ⟨q,by omega⟩
      have := c_intervalo (by omega) (by omega) (by omega) (by omega) hz
      omega
  have heqr : d=r := unicoY a ha (yd.trans hval)
  subst r
  have hi : Signo y (k:Int) (d:Int) := by
    obtain ⟨s,hs⟩ := hdiv
    rcases hki with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨2*s*q,by grind⟩
    · exact Or.inr ⟨2*s*q,by grind⟩
  have hscaled : Signo (2*y) (2*(n:Int)) (2*(d:Int)) := by
    rcases s_trans (Or.inl hnk) hi with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨q,by grind⟩
    · exact Or.inr ⟨q,by grind⟩
  have heq := indice_intervalo (by omega) (by omega) hnhalf hdhalf hscaled
  have he : n=d := by omega
  simpa [he] using And.intro xd yd

theorem indice27_completo (a : Int) (n : Nat) (ha : 2≤a) (hn : 0<n) :
    Nonempty (Indice27 a n (X a n) (Y a n)) := by
  obtain ⟨p⟩ := indice_completo a n ha hn
  have hd := p.dom
  exact ⟨⟨p.u,p.v,p.b,p.s,p.t,2*p.h,p.i,2*p.j,p.q,2*p.r,p.f,by omega,
    p.e1,p.e2,p.e3,by have := p.e4; grind,p.e5,by have := p.e6; grind,p.e7,
    by have := p.e8; grind,p.e9⟩⟩

theorem indice27_iff (a w y : Int) (n : Nat) (ha : 2≤a) (han : (n:Int)≤a)
    (hw : 0<w) (hy : 0<y) (hn : 0<n) :
    Nonempty (Indice27 a n w y) ↔ X a n=w ∧ Y a n=y := by
  constructor
  · rintro ⟨p⟩
    exact indice27_correcto a w y n ha han hw hy hn p
  · rintro ⟨rfl,rfl⟩
    exact indice27_completo a n ha hn

def Guarda (m : Nat) (t v h : Int) : Prop :=
  0<t ∧ 0<v ∧ 0<h ∧ t*t=D ((m:Int)+1)*v*v+1 ∧ v=(m:Int)*h

theorem guarda_correcta (m : Nat) (hm : 0<m) (t v h : Int) (g : Guarda m t v h) :
    (2:Int)^m ≤ t ∧ (m:Int)+1 ≤ t := by
  rcases g with ⟨ht,hv,_,hNorm,hvM⟩
  let c : Int := (m:Int)+1
  have hc : 2≤c := by dsimp [c]; omega
  obtain ⟨l,hX,hY⟩ := clasifica c hc t v ht (by omega) (by dsimp [c]; omega)
  have hl : 0<l := by
    by_cases he : l=0
    · subst l; simp at hY; omega
    omega
  have hmod := (c_base (show Cong (m:Int) c 1 from ⟨1,by dsimp [c]; grind⟩) l).2
  rw [hY,(base_uno l).2] at hmod
  obtain ⟨q,hq⟩ := hmod
  have hmul : (l:Int)=(m:Int)*(h-q) := by grind
  have hpq : 1≤h-q := by
    apply Classical.byContradiction; intro hh
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤m by omega)
      (show h-q≤0 by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left hpq (show (0:Int)≤m by omega)
  have hml : m≤l := by grind
  have h2 := cota_base c 2 hc (by decide) hc m
  have hmg := monoX c hc hml
  have hone := monoX c hc (n:=1) (m:=l) (by omega)
  have hone' : X c 1=c := by simp [XS]
  dsimp [c] at *
  omega

theorem guarda_completa (m : Nat) (hm : 0<m) : ∃ t v h, Guarda m t v h := by
  let c : Int := (m:Int)+1
  have hc : 2≤c := by dsimp [c]; omega
  have g := crecimiento c hc m
  have hy := (c_base (show Cong (m:Int) c 1 from ⟨1,by dsimp [c]; grind⟩) m).2
  rw [(base_uno m).2] at hy
  obtain ⟨q,hq⟩ := hy
  have he : Y c m=(m:Int)*(q+1) := by grind
  have hp := cociente_pos (show 0<Y c m by omega) (show (0:Int)<m by omega) he
  have hn := norma c m
  exact ⟨X c m, Y c m, q+1,g.1,by omega,hp,by change _=D c*_*_+1; omega,he⟩

def PuertoResto (valor modulo resto : Int) : Prop :=
  ∃ mas menos margen : Int, 0<mas ∧ 0<menos ∧ 0<margen ∧ 0<resto ∧
    valor=modulo*(mas-menos)+resto ∧ margen=modulo-resto

theorem puerto_iff (a x r : Int) (n : Nat) (hx : 0<x^n) (hc : x^n < M a x) :
    PuertoResto (R a x n) (M a x) r ↔ r=x^n := by
  have hv : Cong (M a x) (R a x n) (x^n) := reduccion a x n
  constructor
  · rintro ⟨p,q,j,_,_,hj,hr,h1,h2⟩
    have h : Cong (M a x) (R a x n) r := ⟨p-q,by grind⟩
    exact c_intervalo (by omega) (by omega) (by omega) hc (c_trans (c_symm h) hv)
  · intro h; subst r
    obtain ⟨q,hq⟩ := hv
    let p := max q 0+1
    let k := max (-q) 0+1
    have hpk : p-k=q := by dsimp [p,k]; omega
    exact ⟨p,k,M a x-x^n,by dsimp [p]; omega,by dsimp [k]; omega,by omega,hx,
      by rw [hpk]; grind,rfl⟩

theorem calendario (m : Nat) (hm : 0<m) (t v h w P O : Int)
    (g : Guarda m t v h) (hw : 0<w) (hP : 0<P) (cert : Indice27 t m w P) :
    PuertoResto (w+(2-t)*P) (4*t-5) O ↔ O=(2:Int)^m := by
  obtain ⟨hc,htm⟩ := guarda_correcta m hm t v h g
  have ht : 2≤t := by omega
  obtain ⟨x,y⟩ := indice27_correcto t w P m ht (by omega) hw hP hm cert
  have hMod : M t 2 = 4*t-5 := by unfold M; grind
  have hVal : R t 2 m = w+(2-t)*P := by simp only [R,x,y]
  rw [←hMod,←hVal]
  exact puerto_iff t 2 O m (Int.pow_pos (by decide)) (by rw [hMod]; omega)

#print axioms indice27_iff
#print axioms guarda_correcta
#print axioms guarda_completa
#print axioms puerto_iff
#print axioms calendario

end H100.H2B
