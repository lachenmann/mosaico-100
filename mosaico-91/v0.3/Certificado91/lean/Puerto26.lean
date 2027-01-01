import Tramo26
namespace E26.Puerto
open E22.Cifras E22.Armonia E22.Puerto E23.Puerto E26.Realiza E26.Salida
open H11.Fuente Etapa15
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {c : Clave} {d R W J G X Y gr gd t u C gc Q : Nat}

open E26.Constantes E26.Literal

def Grafo (c : Clave) (T : Nat → Nat → Nat → Prop) (e p : Nat) :=
  ∃ R W J G X Y gr gd t u C gc Q a b m, Primeras c e p R W J G X Y gr gd t u C gc Q a b m ∧
    T a b J

structure Puerto (T : Nat → Nat → Nat → Prop) : Prop where
  ida : ∀ {a b J}, 0<a → 1<J → J≤a+1 → T a b J → cierre a b J
  vuelta : ∀ {a b J}, 2≤a → b%2=0 → 1<J → J≤a+1 → cierre a b J → T a b J

theorem binario : Puerto cierre :=
  ⟨fun _ _ _ h => h, fun _ _ _ _ h => h⟩

theorem grafo {e p : Nat} (f : Pos c) (he : 0<e) (hp : 0<p) (hd : e*(p*p)%2=0)
    {T : Nat → Nat → Nat → Prop} (ht : Puerto T) :
    Entre c (e*(p*p)) ↔ Grafo c T e p := by
  constructor
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,h,z⟩
    obtain ⟨ha,hb,hj,hs⟩ := terminal f.theta f.pequena h hd z
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,izq c R W J G X,der J G Y C gr,_,
      E26.Literal.arma f he hp h rfl rfl rfl,ht.vuelta ha hb hj hs z⟩
  · rintro ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,a,b,m,h,z⟩
    obtain ⟨h0,rfl,rfl,_⟩ := E26.Literal.lee f h
    obtain ⟨_,hj,_,_,_,_,ha⟩ := E26.Salida.cotas f.theta f.pequena h0
    exact ⟨R,W,J,G,X,Y,gr,gd,t,u,C,gc,Q,h0,ht.ida (by omega) (by omega) (by omega) z⟩

theorem completa {i p : Nat} (hi : 0<i) (hp : 0<p)
    {T : Nat → Nat → Nat → Prop} (ht : Puerto T) :
    Emite i p ↔ Grafo (clave E26.Realiza.realiza) T (2*q i) p := by
  have hd : 2*q i*(p*p)%2=0 := by rw [Nat.mul_assoc,Nat.mul_mod_right]
  exact (caracterizacion hi hp).trans
    ((E26.Salida.lista listaPos.theta listaPos.pequena hd).trans
      (grafo listaPos (Nat.mul_pos (by decide) (qpos i)) hp hd ht))

theorem treintaTres {i p : Nat} (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ Grafo (clave E26.Realiza.realiza) cierre (2*q i) p :=
  completa hi hp binario

theorem bits : (clave E26.Realiza.realiza).theta < 2^2122317737 := by
  have h {b l o : Nat} (h : b+1<l) : E23.Mascara.umbral b l o < 2^(l+1) := by
    have hx := Nat.pow_lt_pow_right (a:=2) (by decide) h
    rw [E23.Mascara.umbral,Nat.pow_succ]
    omega
  have m := E23.Puerto.margen logro.1
  rw [m.ht,← show L E26.Realiza.realiza+1=2122317737 by rw [logro.2.2]]
  apply h
  rw [logro.2.2,dimensiones.1]
  decide

#print axioms grafo
#print axioms completa
#print axioms treintaTres
#print axioms bits
end E26.Puerto
