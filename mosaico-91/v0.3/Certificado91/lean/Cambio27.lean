import Puerto26
import ahorro15puerto
namespace E27.Cambio
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Realiza E26.Salida
open E26.Literal E26.Constantes H11.Fuente Etapa15
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

variable {c : Clave} {d R W J G X Y gr gd t u C gc Q a b m e p : Nat}

def Ajustado (a b J : Nat) : Prop :=
  b%2=0 ∧ ((a-1) &&& b)=0 ∧ ∃ j : Nat, J=2^j

theorem bit (f : Pos c) (ki : c.K%2=1)
    (h : Datos c d R W J G X Y gr gd t u C gc Q)
    (hd : d%2=0) {j : Nat} (hj : J=2^j) :
    (izq c R W J G X)%2=1 ∧ (der J G Y C gr)%2=0 := by
  have hg := (cotas f.theta f.pequena h).2.1
  have hY := obligada f.theta f.pequena h hd hj
  have hb := (paridad f.theta f.pequena h hj).mp hY
  have hp := parPot hj (by omega)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,eq,_,xy,_⟩ := h
  have go : ((R-1)*G)%2=1 := by omega
  rw [Nat.mul_mod] at go
  have gv : G%2=1 := by
    by_cases z : G%2=0
    · rw [z,Nat.mul_zero] at go
      contradiction
    · omega
  have a0 : (X+Y)%2=1 := by rw [xy,Nat.mul_mod,ki,gv]
  have xo : X%2=1 := by omega
  refine ⟨?_, hb⟩
  unfold izq
  rw [Nat.add_mod,Nat.mul_mod J,hp,Nat.zero_mul,xo]

theorem ajusta (f : Pos c) (ki : c.K%2=1)
    (h : Datos c d R W J G X Y gr gd t u C gc Q) (hd : d%2=0) :
    cierre (izq c R W J G X) (der J G Y C gr) J ↔
      Ajustado (izq c R W J G X) (der J G Y C gr) J := by
  constructor
  · rintro ⟨⟨j,hj⟩,z⟩
    obtain ⟨hl,hb⟩ := bit f ki h hd hj
    exact ⟨hb,(Etapa15.Puerto.bitBajo hl hb).mpr z,j,hj⟩
  · rintro ⟨hb,z,j,hj⟩
    exact ⟨⟨j,hj⟩,(Etapa15.Puerto.bitBajo (bit f ki h hd hj).1 hb).mp z⟩

def Tabla (c : Clave) (T : Nat → Nat → Nat → Prop) (e p : Nat) : Prop :=
  ∃ R W J G X Y gr gd t u C gc Q a b m,
    Primeras c e p R W J G X Y gr gd t u C gc Q a b m ∧ T a m J

def Exacta (T : Nat → Nat → Nat → Prop) : Prop :=
  ∀ {a b J : Nat}, 16<J → J≤a → (T a (a+2*b) J ↔ Ajustado a b J)

theorem cambio {T : Nat → Nat → Nat → Prop} (hT : Exacta T)
    (f : Pos c) (ki : c.K%2=1) (hd : e*(p*p)%2=0)
    (h : Primeras c e p R W J G X Y gr gd t u C gc Q a b m) :
    cierre a b J ↔ T a m J := by
  obtain ⟨h0,rfl,rfl,rfl⟩ := E26.Literal.lee f h
  obtain ⟨_,hj,_,_,_,_,ha⟩ := cotas f.theta f.pequena h0
  exact (ajusta f ki h0 hd).trans (hT hj ha).symm

theorem equivalencia {T : Nat → Nat → Nat → Prop} (hT : Exacta T)
    {i p : Nat} (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ Tabla (clave E26.Realiza.realiza) T (2*q i) p := by
  have hd : 2*q i*(p*p)%2=0 := by rw [Nat.mul_assoc,Nat.mul_mod_right]
  have ki := (E23.Puerto.fiel E26.Realiza.logro.1).impar
  rw [E26.Puerto.treintaTres hi hp]
  constructor
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,h,z⟩
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,h,(cambio hT listaPos ki hd h).mp z⟩
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,h,z⟩
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,h,(cambio hT listaPos ki hd h).mpr z⟩

#print axioms bit
#print axioms ajusta
#print axioms cambio
#print axioms equivalencia
end E27.Cambio
