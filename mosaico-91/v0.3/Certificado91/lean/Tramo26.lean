import Constantes26
namespace E26.Literal
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Realiza E26.Salida
open H11.Fuente Etapa15
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {c : Clave} {d R W J G X Y gr gd t u C gc Q : Nat}

open E26.Constantes
variable {e p a b m : Nat}

def Primeras (c : Clave) (e p R W J G X Y gr gd t u C gc Q a b m : Nat) :=
  ∃ y14 y41 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y59 y60 y61 y63 y64 : Nat,
  0<R ∧ 0<W ∧ 0<J ∧ 0<gr ∧ 0<gd ∧ 0<t ∧ 0<u ∧ 0<G ∧ 0<C ∧ 0<gc ∧ 0<X ∧ 0<Y ∧ 0<Q ∧ 0<a ∧ 0<b ∧ 0<m ∧ 0<y14 ∧ 0<y41 ∧ 0<y43 ∧ 0<y44 ∧ 0<y45 ∧ 0<y46 ∧ 0<y47 ∧ 0<y48 ∧ 0<y49 ∧ 0<y50 ∧ 0<y51 ∧ 0<y52 ∧ 0<y53 ∧ 0<y54 ∧ 0<y55 ∧ 0<y56 ∧ 0<y57 ∧ 0<y59 ∧ 0<y60 ∧ 0<y61 ∧ 0<y63 ∧ 0<y64 ∧
  c.theta+gr=R ∧ -- A001
  p*p=y41 ∧ -- A002
  e*y41=y43 ∧ -- A004
  y43+gd=R ∧ -- A005
  R*t=W ∧ -- A006
  W*u=J ∧ -- A007
  G*R=y44 ∧ -- A008
  y44+1=y45 ∧ -- A009
  G+J=y45 ∧ -- A010
  2+y46=R ∧ -- A011
  y46*C=y47 ∧ -- A012
  Y+y43=y48 ∧ -- A013
  C+gc=t ∧ -- A014
  X+Y=y49 ∧ -- A015
  c.K*G=y49 ∧ -- A016
  W*c.S=y50 ∧ -- A017
  R*c.E=y51 ∧ -- A018
  c.U+y51=y52 ∧ -- A019
  y52+y50=y53 ∧ -- A020
  X*y53=y14 ∧ -- A021
  gr*y45=y54 ∧ -- A022
  J*y14=y55 ∧ -- A023
  y55+G=y56 ∧ -- A024
  J*y56=y57 ∧ -- A025
  y57+X=a ∧ -- A026
  J*y54=y59 ∧ -- A027
  y59+C=y60 ∧ -- A028
  J*y60=y61 ∧ -- A029
  y61+Y=b ∧ -- A030
  W*Q=y63 ∧ -- A031
  y63+y47=y48 ∧ -- A032
  2*b=y64 ∧ -- A033
  a+y64=m -- A034

theorem hueco {R G J : Nat} (h : 2<R) : (R-1)*G+1=J ↔ G+J=G*R+1 := by
  have h0 : G*R=(R-1)*G+G := by
    rw [Nat.mul_comm G R,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_one_add_one (by omega)]
  omega

theorem lee (f : Pos c) (h : Primeras c e p R W J G X Y gr gd t u C gc Q a b m) :
    Datos c (e*(p*p)) R W J G X Y gr gd t u C gc Q ∧ a=izq c R W J G X ∧
      b=der J G Y C gr ∧ m=a+2*b := by
  obtain ⟨y14,y41,y43,y44,y45,y46,y47,y48,y49,y50,y51,y52,y53,y54,y55,y56,y57,y59,y60,y61,y63,y64,
    hR,hW,hJ,hgr,hgd,ht,hu,hG,hC,hgc,hX,hY,hQ,ha,hb,hm,hy14,hy41,hy43,hy44,hy45,hy46,hy47,hy48,hy49,hy50,hy51,hy52,hy53,hy54,hy55,hy56,hy57,hy59,hy60,hy61,hy63,hy64,
    a1,a2,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34⟩ := h
  have f0 := f.theta
  have pg : 2<R := by rw [←a1]; exact Nat.lt_of_lt_of_le (show 2<c.theta by exact Nat.lt_of_lt_of_le (by decide) f0) (Nat.le_add_right _ _)
  have g46 : y46=R-2 := by rw [←a11,Nat.add_sub_cancel_left]
  simp only [←a2,←a4,←a8,←a9,←a12,←a13,←a15,←a17,←a18,←a19,←a20,←a21,←a22,←a23,←a24,←a25,←a27,←a28,←a29,←a31,←a33,g46] at a5 a10 a16 a26 a30 a32 a34
  refine ⟨⟨hgr,hgd,ht,hu,hC,hgc,hQ,hX,hY,hG,a1.symm,a5.symm,a6.symm,a7.symm,
    (hueco pg).mpr a10,a14,a16.symm,?_⟩,?_,?_,a34.symm⟩
  · rw [← a32,Nat.add_comm]
  · simpa only [izq,A,Nat.add_comm] using a26.symm
  · rw [← a10] at a30
    simpa only [der,Nat.add_comm] using a30.symm

theorem arma (f : Pos c) (he : 0<e) (hp : 0<p)
    (h : Datos c (e*(p*p)) R W J G X Y gr gd t u C gc Q) (pa' : a=izq c R W J G X)
    (pb' : b=der J G Y C gr) (pm : m=a+2*b) :
    Primeras c e p R W J G X Y gr gd t u C gc Q a b m := by
  obtain ⟨hgr,hgd,ht,hu,hC,hgc,hQ,hX,hY,hG,g,gg,w,jj,l,y,xx,eq⟩ := h
  have htheta := f.theta
  have hr : 2<R := by omega
  have hR : 0<R := by omega
  have hW : 0<W := w.symm ▸ Nat.mul_pos hR ht
  have hJ : 0<J := jj.symm ▸ Nat.mul_pos hW hu
  have aguja := (hueco hr).mp l
  have por : 2+(R-2)=R := by omega
  have tt : W*Q+(R-2)*C=Y+e*(p*p) := eq.symm
  have pa : J*(J*(X*(c.U+R*c.E+W*c.S))+G)+X=a := by
    simpa only [izq,A,Nat.add_comm] using pa'.symm
  have pb : J*(J*(gr*(G*R+1))+C)+Y=b := by
    rw [← aguja]
    simpa only [der,Nat.add_comm] using pb'.symm
  have ha : 0<a := by rw [pa',izq]; exact Nat.add_pos_left hX _
  have hb : 0<b := by rw [pb',der]; exact Nat.add_pos_left hY _
  have hm : 0<m := by rw [pm]; exact Nat.add_pos_left ha _
  have hv : 0<R-2 := by omega
  have hU := f.u
  have hS := f.s
  have hE := f.e
  refine ⟨(X*((c.U+(R*c.E))+(W*c.S))),
          (p*p),
          (e*(p*p)),
          (G*R),
          ((G*R)+1),
          (R-2),
          ((R-2)*C),
          (Y+(e*(p*p))),
          (X+Y),
          (W*c.S),
          (R*c.E),
          (c.U+(R*c.E)),
          ((c.U+(R*c.E))+(W*c.S)),
          (gr*((G*R)+1)),
          (J*(X*((c.U+(R*c.E))+(W*c.S)))),
          ((J*(X*((c.U+(R*c.E))+(W*c.S))))+G),
          (J*((J*(X*((c.U+(R*c.E))+(W*c.S))))+G)),
          (J*(gr*((G*R)+1))),
          ((J*(gr*((G*R)+1)))+C),
          (J*((J*(gr*((G*R)+1)))+C)),
          (W*Q),
          (2*b),
          hR,hW,hJ,hgr,hgd,ht,hu,hG,hC,hgc,hX,hY,hQ,ha,hb,hm,
          Nat.mul_pos hX (Nat.add_pos_left (Nat.add_pos_left hU _) _),
          Nat.mul_pos hp hp,
          Nat.mul_pos he (Nat.mul_pos hp hp),
          Nat.mul_pos hG hR,
          Nat.succ_pos _,
          hv,
          Nat.mul_pos hv hC,
          Nat.add_pos_left hY _,
          Nat.add_pos_left hX _,
          Nat.mul_pos hW hS,
          Nat.mul_pos hR hE,
          Nat.add_pos_left hU _,
          Nat.add_pos_left (Nat.add_pos_left hU _) _,
          Nat.mul_pos hgr (Nat.succ_pos _),
          Nat.mul_pos hJ (Nat.mul_pos hX (Nat.add_pos_left (Nat.add_pos_left hU _) _)),
          Nat.add_pos_right _ hG,
          Nat.mul_pos hJ (Nat.add_pos_right _ hG),
          Nat.mul_pos hJ (Nat.mul_pos hgr (Nat.succ_pos _)),
          Nat.add_pos_right _ hC,
          Nat.mul_pos hJ (Nat.add_pos_right _ hC),
          Nat.mul_pos hW hQ,
          Nat.mul_pos (by decide) hb,
          g.symm,rfl,rfl,gg.symm,w.symm,jj.symm,rfl,rfl,aguja,por,rfl,rfl,y,rfl,xx.symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pa,rfl,rfl,rfl,pb,rfl,tt,rfl,pm.symm⟩

#print axioms hueco
#print axioms lee
#print axioms arma
end E26.Literal
