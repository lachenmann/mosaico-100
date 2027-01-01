import Std

namespace H100.B4

def D (a : Int) := a*a-1
def orb (a : Int) : Nat → Int × Int
  | 0 => (1,0)
  | n+1 =>
    let (x,y) := orb a n
    (a*x + D a*y, x+a*y)
abbrev X (a : Int) (n : Nat) := (orb a n).1
abbrev Y (a : Int) (n : Nat) := (orb a n).2

@[simp] theorem X0 (a : Int) : X a 0 = 1 := rfl
@[simp] theorem Y0 (a : Int) : Y a 0 = 0 := rfl
theorem XS (a : Int) (n : Nat) : X a (n+1) = a*X a n+D a*Y a n := rfl
theorem YS (a : Int) (n : Nat) : Y a (n+1) = X a n+a*Y a n := rfl

theorem norma (a : Int) (n : Nat) :
    X a n*X a n-D a*Y a n*Y a n=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [XS, YS]; unfold D at *; grind

def R (a x : Int) (n : Nat) := X a n+(x-a)*Y a n
def M (a x : Int) := 2*a*x-x*x-1

theorem reduccion (a x : Int) (n : Nat) :
    ∃ q : Int, R a x n = x^n + M a x*q := by
  induction n with
  | zero => exact ⟨0, by simp [R]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨x*q+Y a n, ?_⟩
    have hstep : R a x (n+1) = x*R a x n+M a x*Y a n := by
      simp only [R, XS, YS, D, M]
      grind
    rw [hstep, hq, Int.pow_succ]; grind

theorem Dpos (a : Int) (ha : 2 ≤ a) : 0 < D a := by
  have := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ a by omega)
  unfold D; omega

theorem crecimiento (a : Int) (ha : 2 ≤ a) (n : Nat) :
    0 < X a n ∧ (n:Int) ≤ Y a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [XS, YS]
    have h1 := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt ih.1)
    have hn : 0 ≤ Y a n := by omega
    have h2 := Int.mul_le_mul_of_nonneg_right ha hn
    have h3 := Int.mul_nonneg (Int.le_of_lt (Dpos a ha)) hn
    omega

theorem piso (a : Int) (ha : 2 ≤ a) (n : Nat) : a^n ≤ X a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [XS, Int.pow_succ]
    have h1 := Int.mul_le_mul_of_nonneg_left ih (show 0 ≤ a by omega)
    have hp := crecimiento a ha n
    have h2 := Int.mul_nonneg (Int.le_of_lt (Dpos a ha)) (show 0 ≤ Y a n by omega)
    grind

theorem sumas (a : Int) (i j : Nat) :
    X a (i+j) = X a i*X a j+D a*Y a i*Y a j ∧
    Y a (i+j) = X a i*Y a j+Y a i*X a j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Nat.add_succ, XS, YS, ih.1, ih.2]
    grind

-- Congruencia con cociente entero explícito, incluso para residuos negativos.
def Cong (m p q : Int) : Prop := ∃ h : Int, p=q+m*h

theorem c_refl (m p : Int) : Cong m p p := ⟨0, by simp⟩
theorem c_symm {m p q : Int} (h : Cong m p q) : Cong m q p := by
  obtain ⟨u,hu⟩ := h; exact ⟨-u, by grind⟩
theorem c_trans {m p q r : Int} (h : Cong m p q) (g : Cong m q r) : Cong m p r := by
  obtain ⟨u,hu⟩ := h; obtain ⟨v,hv⟩ := g; exact ⟨u+v, by grind⟩
theorem c_add {m p q r s : Int} (h : Cong m p q) (g : Cong m r s) : Cong m (p+r) (q+s) := by
  obtain ⟨u,hu⟩ := h; obtain ⟨v,hv⟩ := g; exact ⟨u+v, by grind⟩
theorem c_mul {m p q r s : Int} (h : Cong m p q) (g : Cong m r s) : Cong m (p*r) (q*s) := by
  obtain ⟨u,hu⟩ := h; obtain ⟨v,hv⟩ := g; exact ⟨u*r+q*v, by grind⟩
theorem c_neg {m p q : Int} (h : Cong m p q) : Cong m (-p) (-q) := by
  obtain ⟨u,hu⟩ := h; exact ⟨-u, by grind⟩
theorem c_base {m a b : Int} (h : Cong m a b) (n : Nat) :
    Cong m (X a n) (X b n) ∧ Cong m (Y a n) (Y b n) := by
  have hd : Cong m (D a) (D b) := c_add (c_mul h h) (c_refl m (-1))
  induction n with
  | zero => exact ⟨c_refl _ _, c_refl _ _⟩
  | succ n ih =>
    rw [XS, XS b, YS, YS b]
    exact ⟨c_add (c_mul h ih.1) (c_mul hd ih.2), c_add ih.1 (c_mul h ih.2)⟩

theorem base_uno (n : Nat) : X 1 n=1 ∧ Y 1 n=(n:Int) := by
  induction n with
  | zero => simp
  | succ n ih => simp [XS, YS, D, ih.1, ih.2]; omega

theorem c_intervalo {m p q : Int} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpm : p < m) (hqm : q < m) (hc : Cong m p q) : p=q := by
  obtain ⟨k,hk⟩ := hc
  by_cases h1 : 1 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left h1 (show 0 ≤ m by omega); grind
  by_cases h2 : k ≤ -1
  · have := Int.mul_le_mul_of_nonneg_left h2 (show 0 ≤ m by omega); grind
  have : k=0 := by omega
  simp_all

theorem indice_intervalo {y n d : Int} (hn : 0<n) (hd : 0<d)
    (hny : n≤y) (hdy : d≤y) (hc : Cong (2*y) n d ∨ Cong (2*y) n (-d)) : n=d := by
  rcases hc with h | ⟨k,hk⟩
  · exact c_intervalo (by omega) (by omega) (by omega) (by omega) h
  by_cases hk1 : k≤0
  · have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤2*y by omega) hk1
    omega
  by_cases hk2 : 2≤k
  · have := Int.mul_le_mul_of_nonneg_left hk2 (show 0 ≤ 2*y by omega)
    grind
  have : k=1 := by omega
  subst k; omega

end H100.B4
namespace H100.B4

theorem cuadrado_mono {s t : Int} (hs : 0≤s) (h : s≤t) : s*s≤t*t := by
  have h1 := Int.mul_le_mul_of_nonneg_left h hs
  have h2 := Int.mul_le_mul_of_nonneg_right h (show 0≤t by omega)
  omega

theorem descenso (a x y : Int) (ha : 2≤a) (hx : 0<x) (hy : 0<y)
    (hn : x*x-D a*y*y=1) :
    0<a*x-D a*y ∧ 0≤a*y-x ∧ a*y-x<y := by
  have hD := Dpos a ha
  have hay := Int.mul_pos (show 0<a by omega) hy
  have hdy := Int.mul_pos hD hy
  have hax := Int.mul_pos (show 0<a by omega) hx
  have hyy := Int.mul_pos hy hy
  have haa := Int.mul_pos (show 0<a by omega) (show 0<a by omega)
  have hpos := Int.mul_pos hD hyy
  have low := Int.mul_pos (show 0 < 2*a-2 by omega) hyy
  have id1 : (a*x)*(a*x)-(D a*y)*(D a*y) = a*a+D a*(y*y) := by
    have h := congrArg (fun t => (a*a)*t) hn
    unfold D at *; grind
  have id2 : x*x-((a-1)*y)*((a-1)*y) = 1+(2*a-2)*(y*y) := by
    unfold D at *; grind
  have id3 : (a*y)*(a*y)-x*x = y*y-1 := by unfold D at *; grind
  refine ⟨?_, ?_, ?_⟩
  · apply Classical.byContradiction; intro h
    have := cuadrado_mono (Int.le_of_lt hax) (show a*x≤D a*y by omega)
    omega
  · apply Classical.byContradiction; intro h
    have hh : a*y+1 ≤ x := by omega
    have sq := cuadrado_mono (show 0≤a*y+1 by omega) hh
    grind
  · apply Classical.byContradiction; intro h
    have hh : x≤(a-1)*y := by grind
    have := cuadrado_mono (Int.le_of_lt hx) hh
    omega

theorem inversa_norma (a x y : Int) (hn : x*x-D a*y*y=1) :
    (a*x-D a*y)*(a*x-D a*y)-D a*(a*y-x)*(a*y-x)=1 := by
  unfold D at *; grind

theorem clasifica (a : Int) (ha : 2≤a) (x y : Int) (hx : 0<x) (hy : 0≤y)
    (hn : x*x-D a*y*y=1) : ∃ n : Nat, X a n=x ∧ Y a n=y := by
  suffices h : ∀ N : Nat, ∀ x : Int, 0<x →
        x*x-D a*(N:Int)*(N:Int)=1 → ∃ n : Nat, X a n=x ∧ Y a n=(N:Int) by
    have he : (y.toNat:Int)=y := by omega
    simpa [he] using h y.toNat x hx (by simpa [he] using hn)
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro x hx hn
    by_cases h0 : N=0
    · subst N; simp at hn
      refine ⟨0, ?_, rfl⟩
      apply Classical.byContradiction; intro h
      have hs := cuadrado_mono (s:=2) (by decide) (show 2≤x by simp only [X0] at h; omega)
      omega
    have hy' : 0<(N:Int) := by omega
    obtain ⟨hxp,hyp,hlt⟩ := descenso a x N ha hx hy' hn
    let v := a*(N:Int)-x
    have he : (v.toNat:Int)=v := by dsimp [v]; omega
    have hp := inversa_norma a x N hn
    obtain ⟨n,hX,hY⟩ := ih v.toNat (by dsimp [v]; omega) (a*x-D a*N) hxp
      (by rw [he]; exact hp)
    refine ⟨n+1, ?_, ?_⟩
    · rw [XS,hX,hY,he]; unfold v D; grind
    · rw [YS,hX,hY,he]; unfold v D; grind

theorem estrictoY (a : Int) (ha : 2≤a) (n : Nat) : Y a n < Y a (n+1) := by
  rw [YS]
  have hp := crecimiento a ha n
  have h := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ Y a n by omega)
  omega

theorem monoY (a : Int) (ha : 2≤a) {n m : Nat} (h : n≤m) : Y a n ≤ Y a m := by
  induction m with
  | zero =>
    have hn : n=0 := by omega
    simp [hn]
  | succ k ih =>
    by_cases hn : n=k+1
    · simp [hn]
    · have h1 := ih (by omega); have h2 := estrictoY a ha k; omega

theorem unicoY (a : Int) (ha : 2≤a) {n m : Nat} (h : Y a n=Y a m) : n=m := by
  by_cases h1 : n<m
  · have := monoY a ha (n:=n+1) (m:=m) (by omega); have := estrictoY a ha n; omega
  by_cases h2 : m<n
  · have := monoY a ha (n:=m+1) (m:=n) (by omega); have := estrictoY a ha m; omega
  omega

end H100.B4


namespace H100.B4

structure Indice (a : Int) (n : Nat) (w y : Int) where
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
  e4 : v = 2*y*y*h
  e5 : b = a+u*i
  e6 : b = 1+2*y*j
  e7 : t = y+u*q
  e8 : t = (n:Int)+2*y*r
  e9 : f = y-(n:Int)+1

structure Potencia (x : Int) (n : Nat) (z : Int) where
  a : Int
  w : Int
  y : Int
  uC : Int
  vC : Int
  hc : Int
  g : Int
  j : Int
  pos : Int
  neg : Int
  dom : 0<a ∧ 0<w ∧ 0<y ∧ 0<uC ∧ 0<vC ∧ 0<hc ∧ 0<g ∧ 0<j ∧ 0<pos ∧ 0<neg
  ind : Indice a n w y
  e10 : uC*uC = D (1+(n:Int)*x)*vC*vC+1
  e11 : vC = (n:Int)*hc
  e12 : g = M a x-uC
  e13 : j = M a x-z
  e14 : w+(x-a)*y-z = M a x*(pos-neg)

theorem cota_base (a x : Int) (ha : 2≤a) (hx : 0<x) (hxa : x≤a) (n : Nat) :
    x^n≤X a n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [XS,Int.pow_succ]
    have hp := crecimiento a ha n
    have h1 := Int.mul_le_mul_of_nonneg_right hxa (Int.pow_nonneg (Int.le_of_lt hx) (m:=n))
    have h2 := Int.mul_le_mul_of_nonneg_left ih (show 0≤a by omega)
    have h3 := Int.mul_nonneg (Int.le_of_lt (Dpos a ha)) (show 0≤Y a n by omega)
    grind

theorem monoX (a : Int) (ha : 2≤a) {n m : Nat} (h : n≤m) : X a n≤X a m := by
  induction m with
  | zero =>
    have hn : n=0 := by omega
    simp [hn]
  | succ k ih =>
    by_cases h0 : n=k+1
    · simp [h0]
    have h1 := ih (by omega)
    have hp := crecimiento a ha k
    have h2 := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hp.1)
    have h3 := Int.mul_nonneg (Int.le_of_lt (Dpos a ha)) (show 0≤Y a k by omega)
    rw [XS]; omega

theorem control (x : Int) (n : Nat) (u v h : Int) (hx : 0<x) (hn : 0<n)
    (hu : 0<u) (hv : 0<v) (hN : u*u=D (1+(n:Int)*x)*v*v+1)
    (hm : v=(n:Int)*h) : x^n≤u := by
  let c := 1+(n:Int)*x
  have hn' : (1:Int)≤n := by omega
  have hcx := Int.mul_le_mul_of_nonneg_right hn' (Int.le_of_lt hx)
  have hc : 2≤c := by dsimp [c]; grind
  obtain ⟨l,hX,hY⟩ := clasifica c hc u v hu (by omega) (by dsimp [c]; omega)
  have hl : 0<l := by
    by_cases he : l=0
    · subst l; simp at hY; omega
    omega
  have hmod := (c_base (show Cong (n:Int) c 1 from ⟨x,rfl⟩) l).2
  rw [hY,(base_uno l).2] at hmod
  obtain ⟨q,hq⟩ := hmod
  have hmul : (l:Int)=(n:Int)*(h-q) := by grind
  have hpq : 1≤h-q := by
    apply Classical.byContradiction; intro hh
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤n by omega)
      (show h-q≤0 by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left hpq (show (0:Int)≤n by omega)
  have hnl : n≤l := by grind
  have hg := cota_base c x hc hx (by dsimp [c]; grind) n
  have := monoX c hc hnl
  omega

theorem potencia_correcta {x z : Int} {n : Nat} (hx : 0<x) (hn : 0<n) (hz : 0<z)
    (p : Potencia x n z)
    (bind : ∀ a w y, 2≤a → 0<w → 0<y → Indice a n w y → X a n=w ∧ Y a n=y) :
    z=x^n := by
  have hd := p.dom
  have hu := control x n p.uC p.vC p.hc hx hn (by omega) (by omega) p.e10 p.e11
  have h12 := p.e12
  have h13 := p.e13
  have ha : 2≤p.a := by
    apply Classical.byContradiction; intro h
    have hh := Int.mul_le_mul_of_nonneg_right (show p.a≤1 by omega) (Int.le_of_lt hx)
    have hs := Int.mul_nonneg (show 0≤x-1 by omega) (show 0≤x-1 by omega)
    unfold M at h12; grind
  obtain ⟨hX,hY⟩ := bind _ _ _ ha (by omega) (by omega) p.ind
  obtain ⟨q,hq⟩ := reduccion p.a x n
  unfold R at hq; rw [hX,hY] at hq
  have h14 := p.e14
  have hc : Cong (M p.a x) z (x^n) := ⟨q-(p.pos-p.neg), by grind⟩
  exact c_intervalo (by omega) (Int.le_of_lt (Int.pow_pos hx)) (by omega) (by omega) hc

theorem potencia_completa {x : Int} {n : Nat} (hx : 0<x) (hn : 0<n)
    (bind : ∀ a, 2≤a → Nonempty (Indice a n (X a n) (Y a n))) :
    Nonempty (Potencia x n (x^n)) := by
  let c := 1+(n:Int)*x
  have hh := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤n by omega) (Int.le_of_lt hx)
  have hc : 2≤c := by dsimp [c]; grind
  have hcpos := crecimiento c hc n
  have hV := (c_base (show Cong (n:Int) c 1 from ⟨x,rfl⟩) n).2
  rw [(base_uno n).2] at hV
  obtain ⟨q,hq⟩ := hV
  have hmul : Y c n=(n:Int)*(1+q) := by grind
  have hH : 0<1+q := by
    apply Classical.byContradiction; intro hl
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤n by omega)
      (show 1+q≤0 by omega)
    omega
  let a := X c n+x^n+x*x+2
  have hz := Int.pow_pos (m:=n) hx
  have hxx := Int.mul_nonneg (Int.le_of_lt hx) (Int.le_of_lt hx)
  have ha : 2≤a := by dsimp [a]; omega
  have hM : X c n<M a x ∧ x^n<M a x := by
    have hl := Int.mul_le_mul_of_nonneg_left (show 1≤x by omega) (show 0≤a by omega)
    dsimp [M,a] at *; grind
  obtain ⟨idx⟩ := bind a ha
  obtain ⟨k,hk⟩ := reduccion a x n
  have hp := crecimiento a ha n
  let pos := 1+max k 0
  let neg := 1+max (-k) 0
  have hsign : 0<pos ∧ 0<neg ∧ pos-neg=k := by dsimp [pos,neg]; omega
  refine ⟨⟨a,X a n,Y a n,X c n,Y c n,1+q,M a x-X c n,M a x-x^n,pos,neg,
    by omega, idx, ?_, hmul, rfl, rfl, ?_⟩⟩
  · have := norma c n; change X c n*X c n=D c*Y c n*Y c n+1; omega
  · unfold R at hk; rw [hsign.2.2]; omega

end H100.B4

namespace H100.B4

theorem compone (a : Int) (d h : Nat) :
    X a (d*h)=X (X a d) h ∧ Y a (d*h)=Y a d*Y (X a d) h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.mul_succ]
    obtain ⟨hx,hy⟩ := sumas a (d*h) d
    rw [hx,hy,ih.1,ih.2,XS,YS]
    have hn := norma a d
    unfold D at *; grind

theorem c_cero (m k : Int) : Cong m (m*k) 0 := ⟨k,by grind⟩
theorem c_anula {m v w : Int} (h : Cong m v 0) : Cong m (v*w) 0 := by
  simpa using c_mul h (c_refl m w)
theorem c_cancela {m v w : Int} (hinv : Cong m (v*v) 1) (h : Cong m (v*w) 0) :
    Cong m w 0 := by
  obtain ⟨s,hs⟩ := hinv; obtain ⟨q,hq⟩ := h
  exact ⟨v*q-w*s,by grind⟩
theorem c_pot {m v w : Int} (h : Cong m v w) (k : Nat) : Cong m (v^k) (w^k) := by
  induction k with
  | zero => simp [c_refl]
  | succ n ih => simpa only [Int.pow_succ] using c_mul ih h

theorem indice_divide (a : Int) (ha : 2≤a) (d m : Nat) (hd : 0<d)
    (H : Cong (Y a d) (Y a m) 0) : ∃ t : Nat, m=d*t := by
  let t := m/d
  let r := m%d
  have he : d*t+r=m := Nat.div_add_mod m d
  have hr : r<d := Nat.mod_lt m hd
  have hy := (compone a d t).2
  have h0 : Cong (Y a d) (Y a (d*t)) 0 := ⟨Y (X a d) t, by grind⟩
  have ht := (sumas a (d*t) r).2
  rw [he] at ht
  have hzy := c_anula (w:=X a r) h0
  have hred : Cong (Y a d) (X a (d*t)*Y a r) 0 := by
    obtain ⟨q,hq⟩ := H; obtain ⟨s,hs⟩ := hzy; exact ⟨q-s,by grind⟩
  have hnorm := norma a (d*t)
  have hi : Cong (Y a d) (X a (d*t)*X a (d*t)) 1 := by
    refine ⟨D a*Y (X a d) t*Y a (d*t), ?_⟩; grind
  have hzr := c_cancela hi hred
  have hr0 := crecimiento a ha r
  have hrd := monoY a ha (n:=r+1) (m:=d) (by omega)
  have hrs := estrictoY a ha r
  have hz : Y a r=0 := c_intervalo (by omega) (by omega) (by omega) (by omega) hzr
  have hrz : r=0 := by omega
  exact ⟨t,by omega⟩

theorem elevacion {w y : Int} (h : Cong y (w*w) 1) (t : Nat) :
    Cong y (X w t) (w^t) ∧ Cong y (Y w t) ((t:Int)*w^t*w) := by
  obtain ⟨z,hz⟩ := h
  induction t with
  | zero => simp [c_refl]
  | succ t ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih
    rw [XS,YS,Int.pow_succ]
    constructor
    · exact ⟨w*u+z*Y w t,by unfold D; grind⟩
    · exact ⟨u+w*v-z*w^t,by grind⟩

theorem uno_pot (t : Nat) : (1:Int)^t=1 := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Int.pow_succ,ih]; decide

theorem cuadratica {w y : Int} (hi : Cong y (w*w) 1) (t : Nat) :
    Cong y (Y w t) 0 ↔ Cong y (t:Int) 0 := by
  have hY := (elevacion hi t).2
  let v := w^t*w
  have hv : Cong y (v*v) 1 := by
    have hh := c_mul (c_pot hi t) hi
    have he : (w*w)^t = w^t*w^t := Int.mul_pow ..
    have hu := uno_pot t
    rw [he,hu] at hh
    obtain ⟨q,hq⟩ := hh; exact ⟨q,by dsimp [v]; grind⟩
  constructor
  · intro h
    have h0 := c_trans (c_symm hY) h
    apply c_cancela hv
    obtain ⟨q,hq⟩ := h0; exact ⟨q,by dsimp [v]; grind⟩
  · intro h
    apply c_trans hY
    obtain ⟨q,hq⟩ := h; exact ⟨q*v,by dsimp [v]; grind⟩

theorem indice_cuadratico (a : Int) (ha : 2≤a) (d m : Nat) (hd : 0<d)
    (hs : Cong (Y a d*Y a d) (Y a m) 0) : Cong (Y a d) (m:Int) 0 := by
  let y := Y a d
  let w := X a d
  obtain ⟨u,hu⟩ := hs
  obtain ⟨t,ht⟩ := indice_divide a ha d m hd ⟨y*u,by dsimp [y]; grind⟩
  have hnorm := norma a d
  have hi : Cong y (w*w) 1 := ⟨D a*y, by dsimp [w,y]; grind⟩
  have hcomp := (compone a d t).2
  have hy := (crecimiento a ha d).2
  have hyt : Cong y (Y w t) 0 := by
    refine ⟨u, ?_⟩
    apply Int.eq_of_mul_eq_mul_left (a:=y) (by dsimp [y]; omega)
    dsimp [w,y] at *; grind
  obtain ⟨s,hs⟩ := (cuadratica hi t).mp hyt
  exact ⟨(d:Int)*s,by rw [ht]; simp; dsimp [y] at hs; grind⟩

end H100.B4


namespace H100.B4

def Signo (m x y : Int) : Prop := Cong m x y ∨ Cong m x (-y)

theorem s_trans {m x y z : Int} (h : Signo m x y) (g : Signo m y z) : Signo m x z := by
  rcases h with h | h <;> rcases g with g | g
  · exact Or.inl (c_trans h g)
  · exact Or.inr (c_trans h g)
  · exact Or.inr (c_trans h (c_neg g))
  · exact Or.inl (c_trans h (by simpa using c_neg g))

theorem doble (a : Int) (m : Nat) :
    X a (2*m)=2*X a m*X a m-1 ∧ Y a (2*m)=2*X a m*Y a m := by
  have hn := norma a m
  have he : 2*m=m+m := by omega
  rw [he]
  have hh := sumas a m m
  grind

theorem traslada (a : Int) (m l : Nat) :
    Cong (X a m) (Y a (2*m+l)) (-Y a l) := by
  have hh := (sumas a (2*m) l).2
  have d := doble a m
  rw [d.1,d.2] at hh
  exact ⟨2*X a m*Y a l+2*Y a m*X a l,by grind⟩

theorem refleja (a : Int) (m k r : Nat) (he : k+r=2*m) :
    Cong (X a m) (Y a k) (Y a r) := by
  have hs := sumas a k r
  rw [he] at hs
  have hn := norma a r
  have inv : Y a k=Y a (2*m)*X a r-X a (2*m)*Y a r := by
    rw [hs.1,hs.2]
    have := congrArg (fun s => Y a k*s) hn
    grind
  have d := doble a m
  rw [d.1,d.2] at inv
  exact ⟨2*Y a m*X a r-2*X a m*Y a r,by grind⟩

theorem pliega (a : Int) (m : Nat) (hm : 0<m) (k : Nat) :
    ∃ r : Nat, r≤m ∧ Signo (2*(m:Int)) (k:Int) (r:Int) ∧
      Signo (X a m) (Y a k) (Y a r) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k≤m
    · exact ⟨k,hk,Or.inl (c_refl _ _),Or.inl (c_refl _ _)⟩
    by_cases hk2 : k≤2*m
    · let r := 2*m-k
      have hr : k+r=2*m := by dsimp [r]; omega
      exact ⟨r,by omega,Or.inr ⟨1,by omega⟩,Or.inl (refleja a m k r hr)⟩
    let l := k-2*m
    have hl : 2*m+l=k := by dsimp [l]; omega
    obtain ⟨r,hr,hi,hy⟩ := ih l (by omega)
    refine ⟨r,hr,s_trans (Or.inl ⟨1,by omega⟩) hi,?_⟩
    exact s_trans (Or.inr (by rw [←hl]; exact traslada a m l)) hy

theorem separa (a u v y : Int) (ha : 2≤a) (hu : 0<u) (hy : 0<y)
    (hv : 2*y≤v) (hn : u*u=D a*v*v+1) : v+y<u := by
  have hd : 3≤D a := by have := cuadrado_mono (s:=2) (by decide) ha; unfold D; omega
  have hv2 := Int.mul_nonneg (show 0≤v by omega) (show 0≤v by omega)
  have hb := Int.mul_le_mul_of_nonneg_right hd hv2
  apply Classical.byContradiction; intro h
  have hs := cuadrado_mono (s:=2*u) (by omega) (show 2*u≤3*v by omega)
  grind

theorem indice_correcto (a w y : Int) (n : Nat) (ha : 2≤a) (hw : 0<w) (hy : 0<y)
    (hn : 0<n) (p : Indice a n w y) : X a n=w ∧ Y a n=y := by
  have dom := p.dom
  obtain ⟨d,xd,yd⟩ := clasifica a ha w y hw (by omega) (by have := p.e1; omega)
  obtain ⟨m,xm,ym⟩ := clasifica a ha p.u p.v (by omega) (by omega) (by have := p.e2; omega)
  have hb : 2≤p.b := by have := p.e5; have := Int.mul_pos (show 0<p.u by omega) (show 0<p.i by omega); omega
  obtain ⟨k,xk,yk⟩ := clasifica p.b hb p.s p.t (by omega) (by omega) (by have := p.e3; omega)
  have hd : 0<d := by
    by_cases he : d=0
    · subst d; simp at yd; omega
    omega
  have hm : 0<m := by
    by_cases he : m=0
    · subst m; simp at ym; omega
    omega
  have he4 := p.e4
  have hdiv := indice_cuadratico a ha d m hd (by rw [yd,ym]; exact ⟨2*p.h,by grind⟩)
  rw [yd] at hdiv
  have hb1 : Cong p.u p.b a := ⟨p.i,p.e5⟩
  have hb2 : Cong (2*y) p.b 1 := ⟨p.j,p.e6⟩
  have haY := (c_base hb1 k).2
  have hiY := (c_base hb2 k).2
  rw [yk] at haY hiY
  rw [(base_uno k).2] at hiY
  have hya : Cong p.u y (Y a k) := c_trans (c_symm ⟨p.q,p.e7⟩) haY
  have hnk : Cong (2*y) (n:Int) (k:Int) := c_trans (c_symm ⟨p.r,p.e8⟩) hiY
  obtain ⟨r,hr,hki,hkr⟩ := pliega a m hm k
  rw [xm] at hkr
  have h' := s_trans (Or.inl hya) hkr
  have hym := monoY a ha hr
  rw [ym] at hym
  have hyr := crecimiento a ha r
  have hyy := Int.mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤2*y by omega)
  have hv := Int.mul_le_mul_of_nonneg_left (show 1≤p.h by omega)
    (Int.mul_nonneg (show 0≤2*y by omega) (by omega : 0≤y))
  have hbound := separa a p.u p.v y ha (by omega) hy (by grind) p.e2
  have hval : y=Y a r := by
    rcases h' with h | h
    · exact c_intervalo (by omega) (by omega) (by omega) (by omega) h
    · have hz : Cong p.u (y+Y a r) 0 := by obtain ⟨q,hq⟩ := h; exact ⟨q,by omega⟩
      have := c_intervalo (by omega) (by omega) (by omega) (by omega) hz
      omega
  have heqr : d=r := unicoY a ha (yd.trans hval)
  subst r
  have hi : Signo (2*y) (k:Int) (d:Int) := by
    obtain ⟨s,hs⟩ := hdiv
    rcases hki with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact Or.inl ⟨s*q,by grind⟩
    · exact Or.inr ⟨s*q,by grind⟩
  have hdy := (crecimiento a ha d).2
  have ef := p.e9
  have hnd := indice_intervalo (y:=y) (n:=(n:Int)) (d:=(d:Int)) (by omega) (by omega)
    (by omega) (by omega) (s_trans (Or.inl hnk) hi)
  have he : n=d := by omega
  simpa [he] using And.intro xd yd

end H100.B4

namespace H100.B4

theorem cociente_pos {p m q : Int} (hp : 0<p) (hm : 0<m) (he : p=m*q) : 0<q := by
  apply Classical.byContradiction; intro h
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hm) (show q≤0 by omega)
  omega

theorem cuatro (a : Int) (m n : Nat) : Cong (X a m) (Y a (n+4*m)) (Y a n) := by
  have h1 := traslada a m (2*m+n)
  have h2 := c_neg (traslada a m n)
  have e : 2*m+(2*m+n)=n+4*m := by omega
  rw [e] at h1
  simpa using c_trans h1 h2

theorem indice_completo (a : Int) (n : Nat) (ha : 2≤a) (hn : 0<n) :
    Nonempty (Indice a n (X a n) (Y a n)) := by
  let y := Y a n
  let w := X a n
  let h := n*y.toNat
  let m := 2*h
  let v := Y a m
  let u := X a m
  have hxy := crecimiento a ha n
  have hy : 0<y := by dsimp [y]; omega
  have hcast : (y.toNat:Int)=y := by omega
  have hh : (h:Int)=(n:Int)*y := by simp [h,hcast]
  have hm : (m:Int)=2*(n:Int)*y := by dsimp [m]; grind
  have hny := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤n by omega) (Int.le_of_lt hy)
  have hvm := crecimiento a ha m
  have hv : 0<v := by dsimp [v]; grind
  have hu : 0<u := hvm.1
  have hnorm := norma a n
  have hwi : Cong y (w*w) 1 := ⟨D a*y,by dsimp [w,y]; grind⟩
  obtain ⟨j,hj⟩ := (cuadratica hwi y.toNat).mpr ⟨1,by omega⟩
  have hsub := (compone a n y.toNat).2
  have hsub' : Y a h=y*y*j := by change Y a (n*y.toNat)=_; rw [hsub]; dsimp [w,y] at *; grind
  let H := X a h*j
  have he4 : v=2*y*y*H := by
    change Y a (2*h)=_
    rw [(doble a h).2,hsub']; dsimp [H]; grind
  have hf := cociente_pos hv (Int.mul_pos (show 0<2*y by omega) hy) he4
  have hnorm2 : u*u=D a*v*v+1 := by have := norma a m; dsimp [u,v]; omega
  have hmod : Cong (2*y) (u*u) 1 := ⟨D a*y*H*v,by grind⟩
  let i := (1+(2*y-1)*a)*u
  let b := a+u*i
  have hia := Int.mul_pos (show 0<2*y-1 by omega) (show 0<a by omega)
  have hi : 0<i := Int.mul_pos (by omega) hu
  have hbi := Int.mul_pos hu hi
  have hb : 2≤b := by dsimp [b]; omega
  have hba : Cong u b a := ⟨i,rfl⟩
  have hb1 : Cong (2*y) b 1 := by
    obtain ⟨s,hs⟩ := hmod
    refine ⟨a+(1+(2*y-1)*a)*s,?_⟩
    dsimp [b,i]; grind
  obtain ⟨J,hJ⟩ := hb1
  have hJp := cociente_pos (p:=b-1) (m:=2*y) (q:=J) (by omega) (by omega) (by omega)
  let k := n+4*m
  let s := X b k
  let t := Y b k
  have hst := crecimiento b hb k
  have hky : (y:Int)<(k:Int) := by dsimp [k]; grind
  have hkn : n<k := by dsimp [k]; omega
  have htY := (c_base hba k).2
  have htY' : Cong u t y := c_trans htY (cuatro a m n)
  obtain ⟨Q,hQ⟩ := htY'
  have hQp := cociente_pos (p:=t-y) (m:=u) (q:=Q) (by dsimp [t]; omega) hu (by omega)
  have htn := (c_base (show Cong (2*y) b 1 from ⟨J,hJ⟩) k).2
  rw [(base_uno k).2] at htn
  have hkn' : Cong (2*y) (k:Int) (n:Int) := ⟨4*(n:Int),by dsimp [k]; grind⟩
  obtain ⟨P,hP⟩ := c_trans htn hkn'
  have hPp := cociente_pos (p:=t-(n:Int)) (m:=2*y) (q:=P) (by dsimp [t]; omega)
    (by omega) (by change Y b k-(n:Int)=_; omega)
  refine ⟨⟨u,v,b,s,t,H,i,J,Q,P,y-(n:Int)+1,?_,?_,hnorm2,?_,he4,rfl,hJ,hQ,hP,rfl⟩⟩
  · change 0<u ∧ 0<v ∧ 0<b ∧ 0<X b k ∧ 0<Y b k ∧ 0<H ∧ 0<i ∧ 0<J ∧ 0<Q ∧
      0<P ∧ 0<y-(n:Int)+1
    have hyN : (n:Int)≤y := hxy.2
    omega
  · omega
  · have := norma b k; dsimp [s,t]; omega

theorem b4_iff (x z : Int) (n : Nat) (hx : 0<x) (hn : 0<n) (hz : 0<z) :
    Nonempty (Potencia x n z) ↔ z=x^n := by
  constructor
  · rintro ⟨p⟩
    exact potencia_correcta hx hn hz p (fun a w y ha hw hy i => indice_correcto a w y n ha hw hy hn i)
  · intro h
    subst z
    exact potencia_completa hx hn (fun a ha => indice_completo a n ha hn)

#print axioms b4_iff
end H100.B4

