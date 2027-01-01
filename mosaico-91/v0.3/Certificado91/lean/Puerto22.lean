import Marca22
namespace E22.Puerto
open E22.Cifras E22.Selector E22.Marca E22.Armonia E17.Fichas Mosaico96.Enlace
open E18.Cinta E21.Concreta H11.Fuente Etapa15

theorem dos {a b n : Nat} (h : a*b=2^n) : ∃ r, a=2^r := by
  induction n generalizing a b with
  | zero =>
    have hp : 0<a*b := by rw [h];decide
    have := Nat.le_mul_of_pos_right a (show 0<b by cases b <;> simp_all)
    have : 0<a := by cases a <;> simp_all
    rw [Nat.pow_zero] at h
    exact ⟨0,by rw [Nat.pow_zero];omega⟩
  | succ n ih =>
    rw [Nat.pow_succ'] at h
    by_cases ea : a%2=0
    · have e : a=2*(a/2) := by omega
      rw [e,Nat.mul_assoc] at h
      obtain ⟨r,hr⟩ := ih (Nat.eq_of_mul_eq_mul_left (by decide) h)
      exact ⟨r+1,by rw [Nat.pow_succ',←hr];omega⟩
    · have m := congrArg (fun i => i%2) h
      change a*b%2=2*2^n%2 at m
      rw [Nat.mul_mod_right,Nat.mul_mod,show a%2=1 by omega,Nat.one_mul,Nat.mod_mod] at m
      rw [show b=2*(b/2) by omega,Nat.mul_left_comm] at h
      exact ih (Nat.eq_of_mul_eq_mul_left (by decide) h)

theorem fraccion {R r h : Nat} (hr : R=2^r) (gt : 16<R) (a : R≤2^h) :
    ∃ w s, 0<w ∧ s<r ∧ 2^h=R^w*2^s := by
  have g : 0<r := by cases r <;> simp_all
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hr ▸ a : 2^r≤2^h)
  refine ⟨h/r,h%r,Nat.div_pos le g,Nat.mod_lt h g,?_⟩
  rw [hr,←Nat.pow_mul,←Nat.pow_add,Nat.div_add_mod]

theorem escala {R r j G : Nat} (hr : R=2^r) (gt : 16<R)
    (a : R≤2^j) (b : (R-1)*G+1=2^j) : ∃ N, 0<N ∧ 2^j=R^N ∧ G=unos R N := by
  obtain ⟨N,s,hn,hs,e⟩ := fraccion hr gt a
  have sm : 2^s<R := hr.symm ▸ Nat.pow_lt_pow_right (by decide) hs
  have p := geometrica (R:=R) (by omega) N
  have z : (R-1) ∣ 2^s-1 := by
    rw [e,←p,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at b
    refine ⟨G-unos R N*2^s,?_⟩
    rw [Nat.mul_sub];omega
  have eq := Nat.eq_zero_of_dvd_of_lt z (by omega)
  have t : 2^s=1 := by have := Nat.two_pow_pos s;omega
  rw [t,Nat.mul_one] at e
  exact ⟨N,hn,e,Nat.eq_of_mul_eq_mul_left (show 0<R-1 by omega) (by omega)⟩

variable {c : Clave} {R W J G d X Y r N : Nat}

def Prefijo (c : Clave) (R W J G X Y d : Nat) :=
  ∃ gr gd t u C gc Q : Nat,
  0<gr ∧ 0<gd ∧ 0<t ∧ 0<u ∧ 0<C ∧ 0<gc ∧ 0<Q ∧ 0<X ∧ 0<Y ∧ 0<G ∧
  R=c.theta+gr ∧ R=d+gd ∧ W=R*t ∧ J=W*u ∧ (R-1)*G+1=J ∧
  C+gc=t ∧ X+Y=c.K*G ∧ Y+d=W*Q+(R-2)*C ∧
  (∃ j, J=2^j) ∧ Y%2=0 ∧ (X &&& Y)=0 ∧ (G &&& C)=0 ∧
  ((X*(c.U+R*c.E+W*c.S)) &&& (gr*(G+J)))=0

def Ajuste (c : Clave) := ∀ r, c.theta<2^r →
    Prueba c (2^r) ∧ ∃ b L, Marca c r b L

theorem elimina (f : Fiel c (tabla M)) (p : Ajuste c)
    (h : Prefijo c R W J G X Y d) :
    ∃ r, R=2^r ∧ c.theta<2^r ∧ Alineado c (2^r) d := by
  obtain ⟨gr,gd,t,u,C,gc,Q,pg,pi,pt,pu,pc,pj,pq,px,py,_,g,i,w,j,e,l,k,v,⟨z,hz⟩,pa,dis,gm,am⟩ := h
  have gt := f.umbral
  have large : 16<R := by omega
  have h1 : R≤W := w.symm ▸ Nat.le_mul_of_pos_right R pt
  have h2 : W≤J := j.symm ▸ Nat.le_mul_of_pos_right W pu
  obtain ⟨a,ha⟩ := dos (j.symm.trans hz)
  obtain ⟨r,hr⟩ := dos (show R*(t*u)=2^z by rw [←Nat.mul_assoc,←w,←j,hz])
  obtain ⟨N,_,hn,hg⟩ := escala hr large (show R≤2^z by omega) (e.trans hz)
  have hj : J=R^N := hz.trans hn
  have ht : c.theta<R := by omega
  obtain ⟨pr,b,L,m⟩ : Prueba c R ∧ ∃ b L, Marca c r b L := by rw [hr];exact p r (by omega)
  obtain ⟨n,s,pn,ps,hw⟩ := fraccion hr large (show R≤2^a by omega)
  have eq : W=R^n*2^s := ha.trans hw
  have le : n≤N := by
    apply (Nat.pow_le_pow_iff_right (show 1<R by omega)).mp
    have := Nat.le_mul_of_pos_right (R^n) (Nat.two_pow_pos s)
    omega
  rw [hg] at k gm
  rw [hg,hj,show gr=R-c.theta by omega,←unos_mas] at am
  have align : s=0 := by
    by_cases zz : s=0
    · exact zz
    have lt : n<N := by
      have gp := Nat.pow_lt_pow_right (a:=2) (by decide) (show 0<s by omega)
      rw [Nat.pow_zero] at gp
      have t1 := Nat.mul_lt_mul_of_pos_left gp (show 0<R^n from Nat.pow_pos (by omega))
      rw [Nat.mul_one] at t1
      exact (Nat.pow_lt_pow_iff_right (show 1<R by omega)).mp (by omega)
    obtain ⟨us,lu,hu,x,y⟩ := E22.Cifras.lee hr (Nat.lt_of_le_of_lt f.pequena ht) k dis
    rw [eq,←x,←lu] at am
    exact fuerza f hr ht pr m hu (by rw [y];exact pa) pn (by omega) ps am
  rw [align,Nat.pow_zero,Nat.mul_one] at eq
  refine ⟨r,hr,by omega,?_⟩
  rw [←hr]
  rw [eq] at am v
  exact ⟨n,N,X,Y,pn,le,px,py,k,dis,pa,by rw [E22.Selector.Acepta,←unos_mas];exact am,
    ⟨t,C,Q,gd,gc,pt,pc,pq,pi,pj,i.symm,w.symm.trans eq,l,v,gm⟩⟩

theorem realiza (hr : R=2^r) (g : c.theta<R) (gt : 16<R)
    (a : Alineado c R d) : ∃ W J G X Y, Prefijo c R W J G X Y d := by
  obtain ⟨w,N,X,Y,hw,le,px,py,eq,dis,pa,mask,t,C,Q,gd,gc,pt,pc,pq,pd,pg,i,l,j,k,m⟩ := a
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le le
  have pu : 0<R^n := Nat.pow_pos (by omega)
  have hG : 0<unos R N := by cases N with
    | zero => omega
    | succ N => rw [unos];omega
  refine ⟨R^w,R^N,unos R N,X,Y,R-c.theta,gd,t,R^n,C,gc,Q,by omega,pd,pt,pu,pc,pg,pq,
    px,py,hG,by omega,i.symm,l.symm,?_,geometrica (by omega) N,j,eq,k,?_,pa,dis,m,mask⟩
  · rw [hn,Nat.pow_add]
  · exact ⟨r*N,by rw [hr,Nat.pow_mul]⟩

theorem equivalencia (f : Fiel c (tabla M)) (p : Ajuste c)
    {i v : Nat} (hi : 0<i) (hv : 0<v) :
    Emite i v ↔ ∃ R W J G X Y, Prefijo c R W J G X Y (2*q i*(v*v)) := by
  rw [E22.Armonia.universal f (fun r h => (p r h).1) hi hv 0]
  constructor
  · rintro ⟨r,_,g,a⟩
    exact ⟨2^r,realiza rfl g (Nat.lt_of_le_of_lt f.umbral g) a⟩
  · rintro ⟨R,W,J,G,X,Y,h⟩
    obtain ⟨r,_,g,a⟩ := elimina f p h
    exact ⟨r,Nat.two_pow_pos r,g,a⟩

#print axioms dos
#print axioms fraccion
#print axioms escala
#print axioms elimina
#print axioms realiza
#print axioms equivalencia
end E22.Puerto
