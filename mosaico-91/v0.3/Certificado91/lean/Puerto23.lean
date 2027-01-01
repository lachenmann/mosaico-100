import Escala23
import Conteo21

namespace E23.Puerto
open E18.Cinta E21.Concreta E22.Armonia E22.Puerto E23.Bordes E23.Escala
open H11.Fuente Etapa15

structure Pesos where
  a : Nat
  n : Nat
  w : Nat
  u : Nat
  e : Nat
  s : Nat
  o : Nat

variable (p : Pesos)
def b := p.a*p.n+p.w
def L := 4*b p+4
def U := 65536*p.u
def E := 65536*p.e
def S := 65537+131072*p.s+2^p.w
def O := 49152+65536*p.o
def banco : Fiel.Banco (C ST GT) (K ST) :=
  ⟨p.a,p.n,fichas,U p,E p,S p,Mascara.umbral (b p) (L p) (O p)⟩
def clave : Clave := Fiel.codigo (banco p)

structure Rango : Prop where
  ha : 17≤p.a
  hn : 277757≤p.n
  hw : 17≤p.w
  hu : 8*(U p+E p)≤2^p.w
  hs : 16*S p≤17*2^p.w
  ho : O p<2^(b p)

variable {p}
theorem margen (r : Rango p) : Margen (clave p) (b p) (L p) (O p) := by
  have hn := r.hn
  have hw := r.hw
  obtain ⟨d,k⟩ := base17 (n:=p.n) r.ha
  have sw : 131072 ∣ 2^p.w := Nat.pow_dvd_pow 2 hw
  have hw2 : 2≤2^p.w := Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤p.w by omega)
  obtain ⟨i,j⟩ := banda (D:=2^p.a) (n:=p.n) (by omega) (by omega)
  obtain ⟨hk,h0,h1,h2⟩ := proporciones i j hw2 r.hu
    (show 2^p.w≤S p by unfold S;omega) r.hs (producto p.a p.n)
  obtain ⟨t,f⟩ := senales (O:=O p) (by unfold O;omega)
  refine ⟨by unfold b;omega,by unfold L;omega,r.ho,rfl,t,f,?_,?_,k,?_,hk,h0,h1,h2⟩
  · change U p%65536=0
    unfold U
    omega
  · change E p%65536=0
    unfold E
    omega
  · change S p%131072=65537
    unfold S
    have := Nat.mod_eq_zero_of_dvd sw
    omega

theorem fiel (r : Rango p) : E22.Selector.Fiel (clave p) (tabla M) := by
  obtain ⟨hk,ht⟩ := cotas (margen r)
  have h : 8≤2^p.a := Nat.le_trans (by decide) (base17 (n:=p.n) r.ha).1
  have g : fichas.length≤p.n := E21.Conteo.cantidad ▸ r.hn
  exact Fiel.construye (p:=banco p) h exacta g hk ht

theorem ajuste_iff (r : Rango p) : Ajuste (clave p) ↔ Centro (clave p) (O p) :=
  ajuste (margen r) (fiel r)

theorem equivalencia (r : Rango p) (h : Centro (clave p) (O p))
    {i v : Nat} (hi : 0<i) (hv : 0<v) :
    Emite i v ↔ ∃ R W J G X Y, Prefijo (clave p) R W J G X Y (2*q i*(v*v)) :=
  E22.Puerto.equivalencia (fiel r) ((ajuste_iff r).mpr h) hi hv

#print axioms margen
#print axioms fiel
#print axioms ajuste_iff
#print axioms equivalencia
end E23.Puerto
