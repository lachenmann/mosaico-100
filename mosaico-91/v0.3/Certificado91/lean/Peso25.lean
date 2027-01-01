import Puerta24
import Ventanas25
namespace E25.Peso
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas
variable {A Q : Type} {p : Banco A Q} {k x y z : Nat} {a : Nat → Nat}
set_option maxHeartbeats 800000

def par (p : Banco A Q) (k : Nat) (f g : Nat → Nat) (x y : Nat) :=
  8*(alta (D p) (k+1) x (equil k (peso p f)) +
     alta (D p) (k+1) y (equil k (peso p g))) + bajo p g*(y%D p)

theorem leePar {f g : Nat → Nat} (h : bajo p f=0) :
    (par p k f g x y/8)%2=0 ↔ bit p k f x = bit p k g y := by
  unfold par bit E24.Filas.marca
  rw [h,Nat.zero_mul]
  omega

theorem oeste (h : Datos p k) (i : Nat) :
    bajo p (tag (horizontal p) i ∘ (codigo p).o)=0 := by
  apply bajoCero
  intro b
  change tag (horizontal p) i (E23.Fiel.lee p _).1=0
  rw [(E23.Fiel.lectura (p:=p) h.hd (.sem b)).1]
  exact neutro _ _ _

theorem norte (h : Datos p k) (i : Nat) :
    bajo p (tag (vertical p) i ∘ (codigo p).n)=0 := by
  apply bajoCero
  intro b
  change tag (vertical p) i (E23.Fiel.lee p _).2.1=0
  rw [(E23.Fiel.lectura (p:=p) h.hd (.sem b)).1]
  exact neutro _ _ _

structure Centros (p : Banco A Q) (k x y z : Nat) (a : Nat → Nat) : Prop where
  una : a (centro 1)=4194307*(x%D p)+8*cuenta (D p) p.n (x/D p)
  dos : a (centro 2)=7*(x%D p)
  tres : a (centro 3)=8*alta (D p) (k+1) x (equil k (mal p))
  cuatro : a (centro 4)=8*alta (D p) (k+1) x (equil k (unica p.L.length))
  hor : ∀ i<19, a (centro (5+i))=par p k (tag (horizontal p) i ∘ (codigo p).o)
    (tag (horizontal p) i ∘ (codigo p).e) x y
  ver : ∀ i<19, a (centro (24+i))=par p k (tag (vertical p) i ∘ (codigo p).n)
    (tag (vertical p) i ∘ (codigo p).s) x z

theorem cuatro (h : Centros p k x y z a) :
    (Pasa a 1 ∧ Pasa a 2 ∧ Pasa a 3 ∧ Pasa a 4) ↔ guardas p k x := by
  simp only [Pasa,show 2≠(1:Nat) by decide,show 3≠(1:Nat) by decide,
    show 4≠(1:Nat) by decide,ite_true,ite_false,h.una,h.dos,h.tres,h.cuatro,
    guardas,forma,filtro,E24.Filas.marca,Nat.add_mul_div_left _ _ (by decide : 0<8),
    Nat.mul_div_cancel_left _ (by decide : 0<8),and_assoc]

theorem hor (d : Datos p k) (h : Centros p k x y z a) (i : Nat) (hi : i<19) :
    Pasa a (5+i) ↔ bit p k (tag (horizontal p) i ∘ (codigo p).o) x =
      bit p k (tag (horizontal p) i ∘ (codigo p).e) y := by
  rw [Pasa,ite_eq_right (show 5+i≠1 by omega),h.hor i hi,leePar (oeste d i)]

theorem ver (d : Datos p k) (h : Centros p k x y z a) (i : Nat) (hi : i<19) :
    Pasa a (24+i) ↔ bit p k (tag (vertical p) i ∘ (codigo p).n) x =
      bit p k (tag (vertical p) i ∘ (codigo p).s) z := by
  rw [Pasa,ite_eq_right (show 24+i≠1 by omega),h.ver i hi,leePar (norte d i)]

theorem todos (d : Datos p k) (h : Centros p k x y z a) :
    (∀ r, 1≤r → r≤42 → Pasa a r) ↔ pruebas42 p k x y z := by
  constructor
  · intro g
    exact ⟨(cuatro h).mp ⟨g 1 (by decide) (by decide),g 2 (by decide) (by decide),
      g 3 (by decide) (by decide),g 4 (by decide) (by decide)⟩,
      fun i hi => (hor d h i hi).mp (g _ (by omega) (by omega)),
      fun i hi => (ver d h i hi).mp (g _ (by omega) (by omega))⟩
  · rintro ⟨hg,hh,hv⟩ r l u
    obtain ⟨g1,g2,g3,g4⟩ := (cuatro h).mpr hg
    have : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨
        (∃ i<19, r=5+i) ∨ (∃ i<19, r=24+i) := by
      by_cases t : 5≤r ∧ r<24
      · exact .inr (.inr (.inr (.inr (.inl ⟨r-5,by omega,by omega⟩))))
      by_cases t' : 24≤r
      · exact .inr (.inr (.inr (.inr (.inr ⟨r-24,by omega,by omega⟩))))
      omega
    rcases this with rfl|rfl|rfl|rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact g1
    · exact g2
    · exact g3
    · exact g4
    · exact (hor d h _ hi).mpr (hh _ hi)
    · exact (ver d h _ hi).mpr (hv _ hi)

open E23.Puerto E23.Bordes E22.Selector

def Coeficientes (r : Pesos) :=
  ∀ {x y z}, parte (clave r).K x → (clave r).valida y → (clave r).valida z →
    ∃ a, Expansion (localiza (clave r) x y z) a ∧ Seguridad a ∧ Centros (banco r) 524286 x y z a

theorem empaqueta {r : Pesos} (h : Rango r) (hn : r.n=524287)
    (ho : Expansion (O r) E25.Ventanas.marca) (ha : Coeficientes r) : Empaque42 r := by
  intro x y z hx hy hz
  obtain ⟨a,he,hs,hc⟩ := ha hx hy hz
  exact (cuarentaDos he hs ho).trans (todos (E24.Enlace.datos h hn) hc)

theorem centra {r : Pesos} (h : Rango r) (hn : r.n=524287)
    (ho : Expansion (O r) E25.Ventanas.marca) (ha : Coeficientes r) :
    Centro (clave r) (O r) :=
  (centro42 h hn).mpr (empaqueta h hn ho ha)

#print axioms leePar
#print axioms oeste
#print axioms norte
#print axioms cuatro
#print axioms todos
#print axioms empaqueta
#print axioms centra
end E25.Peso
