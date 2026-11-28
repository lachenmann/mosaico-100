import B22Puerto

namespace H100.H117

open H100.B4 H100.H2B H100.H22B

def base (a u : Int) := (a-1)*(u*u-1)-1

structure Ancla (a : Int) (n : Nat) (x y : Int) where
  u : Int
  v : Int
  s : Int
  z : Int
  h : Int
  q : Int
  r : Int
  dom : 0<u ∧ 0<v ∧ 0<s ∧ 0<z ∧ 0<h ∧ 0<q ∧ 0<r
  n1 : Norma a x y
  n2 : Norma a u v
  n3 : Norma (base a u) s z
  e4 : v=(y*y)*h
  e7 : z=y+u*q
  e8 : z=(n:Int)+y*r

theorem espejo (a : Int) (k : Nat) :
    (k%2=0 → X (-a) k=X a k ∧ Y (-a) k= -Y a k) ∧
    (k%2=1 → X (-a) k= -X a k ∧ Y (-a) k=Y a k) := by
  have dd : D (-a)=D a := by unfold D; grind
  induction k with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨ex,ey⟩ := ih.2 (by omega)
      rw [XS,YS,XS,YS,ex,ey,dd]
      constructor <;> grind
    · intro h
      obtain ⟨ex,ey⟩ := ih.1 (by omega)
      rw [XS,YS,XS,YS,ex,ey,dd]
      constructor <;> grind

theorem base_ge (a u : Int) (ha : 2≤a) (hu : 2≤u) : 2≤base a u := by
  have hh := cuadrado_mono (s:=2) (by decide) hu
  have := Int.mul_le_mul_of_nonneg_right (show 1≤a-1 by omega) (show 0≤u*u-1 by omega)
  unfold base; omega

theorem residuos (a u v y h : Int) (h2 : Norma a u v) (h4 : v=y*y*h) :
    Cong u (base a u) (-a) ∧ Cong y (base a u) (-1) := by
  constructor
  · exact ⟨u*(a-1),by unfold base; grind⟩
  · refine ⟨(a-1)*(D a*v)*(y*h),?_⟩
    have hh : u*u-1=D a*(v*v) := by unfold Norma at h2; omega
    unfold base
    rw [hh]
    grind

theorem correcto (a x y : Int) (n : Nat) (ha : 2≤a) (han : (n:Int)≤a)
    (hny : (n:Int)≤y) (hx : 0<x) (hy : 0<y) (hn : 0<n) (p : Ancla a n x y) :
    X a n=x ∧ Y a n=y := by
  have dom := p.dom
  have N1 : x*x=D a*y*y+1 := by have := p.n1; unfold Norma at this; grind
  have N2 : p.u*p.u=D a*p.v*p.v+1 := by have := p.n2; unfold Norma at this; grind
  have N3 : p.s*p.s=D (base a p.u)*p.z*p.z+1 := by have := p.n3; unfold Norma at this; grind
  obtain ⟨d,xd,yd⟩ := clasifica a ha x y hx (by omega) (by omega)
  have hd : 0<d := by
    by_cases he : d=0
    · subst d; simp at yd; omega
    omega
  by_cases h1 : y=1
  · have hY : Y a 1=1 := by simp [YS]
    have he := unicoY a ha (yd.trans (h1.trans hY.symm))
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
  obtain ⟨m,xm,ym⟩ := clasifica a ha p.u p.v (by omega) (by omega) (by omega)
  have hm : 0<m := by
    by_cases he : m=0
    · subst m; simp at ym; omega
    omega
  have hm1 := monoX a ha (n:=1) (m:=m) (by omega)
  have hX1 : X a 1=a := by simp [XS]
  have hb := base_ge a p.u ha (by omega)
  obtain ⟨k,_,yk⟩ := clasifica _ hb p.s p.z (by omega) (by omega) (by omega)
  have he4 := p.e4
  have hdiv := indice_cuadratico a ha d m hd (by rw [yd,ym]; exact ⟨p.h,by grind⟩)
  rw [yd] at hdiv
  obtain ⟨hb1,hb2⟩ := residuos a p.u p.v y p.h p.n2 he4
  have haY := (c_base hb1 k).2
  have hiY := (c_base hb2 k).2
  rw [yk] at haY hiY
  have sy := c_trans (c_symm (show Cong p.u p.z y from ⟨p.q,p.e7⟩)) haY
  have sn := c_trans (c_symm (show Cong y p.z (n:Int) from ⟨p.r,p.e8⟩)) hiY
  have par : Signo p.u y (Y a k) ∧ Signo y (n:Int) (k:Int) := by
    by_cases hp : k%2=0
    · rw [((espejo a k).1 hp).2] at sy
      rw [((espejo 1 k).1 hp).2,(base_uno k).2] at sn
      exact ⟨Or.inr sy,Or.inr sn⟩
    · have hp1 : k%2=1 := by omega
      rw [((espejo a k).2 hp1).2] at sy
      rw [((espejo 1 k).2 hp1).2,(base_uno k).2] at sn
      exact ⟨Or.inl sy,Or.inl sn⟩
  obtain ⟨r,hr,hki,hkr⟩ := pliega a m hm k
  rw [xm] at hkr
  have hs := s_trans par.1 hkr
  have hym := monoY a ha hr
  rw [ym] at hym
  have hyr := crecimiento a ha r
  have hyy := Int.mul_le_mul_of_nonneg_left (show 2≤y by omega) (show 0≤y by omega)
  have hv := Int.mul_le_mul_of_nonneg_left (show 1≤p.h by omega)
    (Int.mul_nonneg (show 0≤y by omega) (by omega : 0≤y))
  have hbound := separa a p.u p.v y ha (by omega) hy (by grind) N2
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
    rcases s_trans par.2 hi with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨q,by grind⟩
    · exact Or.inr ⟨q,by grind⟩
  have heq := indice_intervalo (by omega) (by omega) hnhalf hdhalf hscaled
  have he : n=d := by omega
  simpa [he] using And.intro xd yd

theorem levantamiento (a b u y : Int) (m n : Nat)
    (hu : u=X a m) (hy : y=Y a n) (hm : (m:Int)=(n:Int)*y)
    (hn : 0<n) (hmn : n≤m) (hmy : y≤(m:Int))
    (hba : Cong u b (-a)) (hb1 : Cong y b (-1)) :
    ∃ k : Nat, n<k ∧ y<(k:Int) ∧ Cong u (Y b k) y ∧ Cong y (Y b k) (n:Int) := by
  by_cases e : n%2=1
  · let k := n+4*m
    have ek : k%2=1 := by dsimp [k]; omega
    have cA := (c_base hba k).2
    have c1 := (c_base hb1 k).2
    rw [((espejo a k).2 ek).2] at cA
    rw [((espejo 1 k).2 ek).2,(base_uno k).2] at c1
    have cp : Cong u (Y a k) y := by rw [hy,hu]; exact cuatro a m n
    have ci : Cong y (k:Int) (n:Int) := ⟨4*(n:Int),by dsimp [k]; grind⟩
    exact ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,c_trans cA cp,c_trans c1 ci⟩
  · let k := 4*m-n
    have ek : k%2=0 := by dsimp [k]; omega
    have cA := (c_base hba k).2
    have c1 := (c_base hb1 k).2
    rw [((espejo a k).1 ek).2] at cA
    rw [((espejo 1 k).1 ek).2,(base_uno k).2] at c1
    have cp := traslada a m (2*m-n)
    have cr := refleja a m (2*m-n) n (by omega)
    have sub : 2*m+(2*m-n)=k := by dsimp [k]; omega
    rw [sub,←hu] at cp
    rw [←hu,←hy] at cr
    have cs : Cong u (-Y a k) y := c_trans (by simpa using c_neg cp) cr
    have ek' : (k:Int)=4*(m:Int)-(n:Int) := by dsimp [k]; omega
    have ci : Cong y (-(k:Int)) (n:Int) := ⟨-4*(n:Int),by grind⟩
    exact ⟨k,by dsimp [k]; omega,by dsimp [k]; omega,c_trans cA cs,c_trans c1 ci⟩

theorem completo (a : Int) (n : Nat) (ha : 2≤a) (hn : 0<n) :
    Nonempty (Ancla a n (X a n) (Y a n)) := by
  let y := Y a n
  let w := X a n
  let m := n*y.toNat
  let v := Y a m
  let u := X a m
  have hxy := crecimiento a ha n
  have hy : 0<y := by dsimp [y]; omega
  have hcast : (y.toNat:Int)=y := by omega
  have hm : (m:Int)=(n:Int)*y := by simp [m,hcast]
  have hmy := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤n by omega) (Int.le_of_lt hy)
  have hmn := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤y by omega) (show 0≤(n:Int) by omega)
  have hvm := crecimiento a ha m
  have hv : 0<v := by dsimp [v]; grind
  have hu : 0<u := hvm.1
  have hnorm := norma a n
  have hwi : Cong y (w*w) 1 := ⟨D a*y,by dsimp [w,y]; grind⟩
  obtain ⟨j,hj⟩ := (cuadratica hwi y.toNat).mpr ⟨1,by omega⟩
  have hsub := (compone a n y.toNat).2
  have he4 : v=y*y*j := by change Y a (n*y.toNat)=_; rw [hsub]; dsimp [w,y] at *; grind
  have hjpos := cociente_pos hv (Int.mul_pos hy hy) he4
  have n1 : Norma a w y := by dsimp [Norma,w,y]; grind
  have n2 : Norma a u v := by have := norma a m; dsimp [Norma,u,v]; grind
  have hmin := monoX a ha (n:=1) (m:=m) (by omega)
  have hX1 : X a 1=a := by simp [XS]
  have hb := base_ge a u ha (by dsimp [u]; omega)
  obtain ⟨hba,hb1⟩ := residuos a u v y j n2 he4
  obtain ⟨k,hnk,hyk,⟨q,hq⟩,⟨r,hr⟩⟩ :=
    levantamiento a (base a u) u y m n rfl rfl hm hn (by omega) (by omega) hba hb1
  let b := base a u
  have cre := crecimiento b hb k
  have hqpos := cociente_pos (p:=Y b k-y) (m:=u) (q:=q) (by omega) hu (by dsimp [b]; omega)
  have hrpos := cociente_pos (p:=Y b k-(n:Int)) (m:=y) (q:=r) (by omega) hy (by dsimp [b]; omega)
  refine ⟨⟨u,v,X b k,Y b k,j,q,r,?_,n1,n2,?_,he4,hq,hr⟩⟩
  · omega
  · have := norma b k
    change X b k * X b k = 1 + D b * (Y b k * Y b k)
    grind

theorem ancla_iff (a x y : Int) (n : Nat) (hn : 0<n) (ha : 2≤a) (hna : (n:Int)≤a)
    (hny : (n:Int)≤y) (hx : 0<x) (hy : 0<y) :
    Nonempty (Ancla a n x y) ↔ X a n=x ∧ Y a n=y := by
  constructor
  · rintro ⟨p⟩
    exact correcto a x y n ha hna hny hx hy hn p
  · rintro ⟨rfl,rfl⟩
    exact completo a n ha hn

#print axioms ancla_iff
end H100.H117
