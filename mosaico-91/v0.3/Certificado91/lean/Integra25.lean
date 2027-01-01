import Diseno25

namespace E25.Integra
open E22.Selector E22.Cifras E23.Sub E23.Fiel E23.Puerto E23.Bordes
open E25.Arrastre E25.Ventanas E25.Peso E25.Cajas E25.Producto E25.Maximo
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y z : Nat → Nat} {p : Pesos} {f l : Nat}

structure Col (f : Nat) (x : Nat → Nat) : Prop extends Columna x where
  fin : ∀ i, f≤i → x i=0

theorem enlace (hf : 22020097≤f) (hl : f+1≤l) (he : p=arma f (23*l) x y z)
    (hx : Col f x) (hy : Col f y) (hz : Col f z)
    (hp : Proteccion x y z l p.n) (hb : Diseno.Tabla (banco p) 524286 x y z) :
    Rango p ∧ Centro (clave p) (O p) := by
  have f1 : 1≤f := by omega
  have a : p.a=23 := by rw [he];rfl
  have n : p.n=524287 := by rw [he];rfl
  have d : D (banco p) = radix := by change 2^p.a=radix;rw [a]
  have nn : (banco p).n=p.n := rfl
  have h : Rango p := he.symm ▸ rango hx.toColumna hy.toColumna hz.toColumna f1 (by omega : 23*f+5≤23*l)
  have m : Expansion (O p) E25.Ventanas.marca := by rw [he]; exact mascara hf _ _ _ _
  refine ⟨h,centra h n m ?_⟩
  intro u v t hu hv ht
  have sub (i : Nat) (g : (clave p).valida i) : parte (K radix p.n) i := by
    obtain ⟨s,hg⟩ := g
    have h0 := (E23.Fiel.lectura (p:=banco p) (by rw [d];decide) hg).2.1
    rwa [d,nn] at h0
  change parte (K (D (banco p)) (banco p).n) u at hu
  rw [d,nn] at hu
  have hv' := sub _ hv
  have ht' := sub _ ht
  refine ⟨bruto x y z l u v t,?_,
    seguridad hx.toColumna hy.toColumna hz.toColumna (by omega) hp hu hv' ht',?_⟩
  · change Expansion (u*U p+v*E p+t*S p) _
    obtain ⟨a1,a2,a3,_⟩ := columnas hx.toColumna hy.toColumna hz.toColumna f1 (23*l)
    rw [he,a1,a2,a3,Nat.pow_mul 2 23,show 2^(23:Nat)=radix by decide]
    exact expansionTotal hx.fin hy.fin hz.fin l u v t
  · exact Diseno.centros hb d n n (by omega) hu hv' ht'

theorem concreto (hf : f=22020097) (hl : l=22544384) (he : p=arma f (23*l) x y z)
    (hx : Col f x) (hy : Col f y) (hz : Col f z)
    (hp : Proteccion x y z l p.n) (hb : Diseno.Tabla (banco p) 524286 x y z) :
    Rango p ∧ Centro (clave p) (O p) ∧ L p=2122317736 := by
  obtain ⟨h,g⟩ := enlace (by omega) (by omega) he hx hy hz hp hb
  refine ⟨h,g,?_⟩
  have hh (i w : Nat) : L (arma i w x y z)=4*(23*524287+w)+4 := rfl
  rw [he,hh,hl]

#print axioms enlace
#print axioms concreto
end E25.Integra
