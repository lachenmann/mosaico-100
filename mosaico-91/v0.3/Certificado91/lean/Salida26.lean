import Realiza26
namespace E26.Salida
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Realiza
open H11.Fuente Etapa15
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def A (c : Clave) (R W X : Nat) := X*(c.U+R*c.E+W*c.S)
def izq (c : Clave) (R W J G X : Nat) := X+J*(G+J*A c R W X)
def der (J G Y C gr : Nat) := Y+J*(C+J*(gr*(G+J)))

def Datos (c : Clave) (d R W J G X Y gr gd t u C gc Q : Nat) :=
  0<gr ∧ 0<gd ∧ 0<t ∧ 0<u ∧ 0<C ∧ 0<gc ∧ 0<Q ∧ 0<X ∧ 0<Y ∧ 0<G ∧
  R=c.theta+gr ∧ R=d+gd ∧ W=R*t ∧ J=W*u ∧ (R-1)*G+1=J ∧
  C+gc=t ∧ X+Y=c.K*G ∧ Y+d=W*Q+(R-2)*C

def cierre (a b J : Nat) := (∃ j : Nat, J=2^j) ∧ (a &&& b)=0
def Entre (c : Clave) (d : Nat) :=
  ∃ R W J G X Y gr gd t u C gc Q, Datos c d R W J G X Y gr gd t u C gc Q ∧
    cierre (izq c R W J G X) (der J G Y C gr) J

variable {c : Clave} {d R W J G X Y gr gd t u C gc Q : Nat}

theorem cotas (f : 16≤c.theta) (k : c.K≤c.theta)
    (h : Datos c d R W J G X Y gr gd t u C gc Q) :
    16<R ∧ 16<J ∧ X<J ∧ Y<J ∧ G<J ∧ C<J ∧ J≤izq c R W J G X := by
  obtain ⟨pg,_,pt,pu,_,pc,_,px,py,pG,g,_,w,j,e,l,x,_⟩ := h
  have hr : 16<R := by omega
  have ht := Nat.le_mul_of_pos_left t (show 0<R by omega)
  have hw := Nat.le_mul_of_pos_right R pt
  have hj := Nat.le_mul_of_pos_right W pu
  have hg := Nat.le_mul_of_pos_left G (show 0<R-1 by omega)
  have hh := Nat.mul_le_mul_right G (show c.K≤R-1 by omega)
  have hs := Nat.le_mul_of_pos_right J (show 0<G+J*A c R W X by omega)
  unfold izq
  omega

theorem mascara (f : 16≤c.theta) (k : c.K≤c.theta)
    (h : Datos c d R W J G X Y gr gd t u C gc Q) {j : Nat} (hj : J=2^j) :
    (izq c R W J G X &&& der J G Y C gr)=0 ↔
    (X &&& Y)=0 ∧ (G &&& C)=0 ∧ (X*(c.U+R*c.E+W*c.S) &&& (gr*(G+J)))=0 := by
  obtain ⟨_,_,hx,hy,hg,hc,_⟩ := cotas f k h
  unfold izq der A
  rw [separa2 hj hx hy,separa2 hj hg hc]

theorem parPot {j : Nat} (h : J=2^j) (g : 1<J) : J%2=0 := by
  cases j
  · simp at h;omega
  · rw [h,Nat.pow_succ,Nat.mul_mod_left]

theorem paridad (f : 16≤c.theta) (k : c.K≤c.theta)
    (h : Datos c d R W J G X Y gr gd t u C gc Q)
    {j : Nat} (hj : J=2^j) : Y%2=0 ↔ (der J G Y C gr)%2=0 := by
  have b := (cotas f k h).2.1
  have hp := parPot hj (by omega)
  unfold der
  rw [Nat.add_mod,Nat.mul_mod J,hp,Nat.zero_mul,Nat.add_zero,Nat.mod_mod]

theorem obligada (f : 16≤c.theta) (k : c.K≤c.theta)
    (h : Datos c d R W J G X Y gr gd t u C gc Q)
    (hd : d%2=0) {j : Nat} (hj : J=2^j) : Y%2=0 := by
  have hr := (cotas f k h).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,w,jj,_,_,_,e⟩ := h
  obtain ⟨r,hh⟩ := E22.Puerto.dos (show R*(t*u)=2^j by rw [← Nat.mul_assoc,←w,←jj,hj])
  have hp := parPot hh (by omega)
  have hw : W%2=0 := by rw [w,Nat.mul_mod R,hp,Nat.zero_mul]
  have h0 : (R-2)%2=0 := by omega
  have hh' := congrArg (fun z : Nat => z%2) e
  change (Y+d)%2=(W*Q+(R-2)*C)%2 at hh'
  rw [Nat.add_mod Y,Nat.add_mod (W*Q),Nat.mul_mod W,Nat.mul_mod (R-2),hw,h0,hd] at hh'
  omega

theorem lista (f : 16≤c.theta) (k : c.K≤c.theta) (hd : d%2=0) :
    (∃ R W J G X Y, Prefijo c R W J G X Y d) ↔ Entre c d := by
  constructor
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,c',d',e,f',g,h,i,l,m,n,o,p,q,r,s,t',⟨j,hj⟩,_,h1,h2,h3⟩
    have h0 : Datos c d R W J G X Y gr gd t u C gc Q :=
      ⟨a,b,c',d',e,f',g,h,i,l,m,n,o,p,q,r,s,t'⟩
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,h0,⟨j,hj⟩,(mascara f k h0 hj).mpr ⟨h1,h2,h3⟩⟩
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,h0,⟨j,hj⟩,z⟩
    have hy := obligada f k h0 hd hj
    have hm := (mascara f k h0 hj).mp z
    obtain ⟨a,b,c',d',e,f',g,h,i,l,m,n,o,p,q,r,s,t'⟩ := h0
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,c',d',e,f',g,h,i,l,m,n,o,p,q,r,s,t',⟨j,hj⟩,hy,hm⟩

theorem terminal (f : 16≤c.theta) (k : c.K≤c.theta)
    (h : Datos c d R W J G X Y gr gd t u C gc Q) (hd : d%2=0)
    (z : cierre (izq c R W J G X) (der J G Y C gr) J) :
    2≤izq c R W J G X ∧ (der J G Y C gr)%2=0 ∧ 1<J ∧ J≤izq c R W J G X+1 := by
  obtain ⟨_,hj,_,_,_,_,hx⟩ := cotas f k h
  obtain ⟨j,he⟩ := z.1
  exact ⟨by omega,(paridad f k h he).mp (obligada f k h hd he),by omega,by omega⟩

#print axioms cotas
#print axioms mascara
#print axioms obligada
#print axioms lista
#print axioms terminal
end E26.Salida
