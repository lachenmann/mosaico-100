import Mascara23
namespace E23.Bordes
open E23.Mascara E22.Selector E22.Marca E22.Cifras E17.Fichas
variable {A Q : Type} {T : Tabla A Q} {c : Codigo A Q}
variable {b L O r x u v z : Nat}

structure Margen (c : Codigo A Q) (b L O : Nat) : Prop where
  hb : 17≤b
  hl : 2*b+1<L
  ho : O<2^b
  ht : c.theta=umbral b L O
  m14 : O.testBit 14=true
  m15 : O.testBit 15=true
  bajoU : c.U%65536=0
  bajoE : c.E%65536=0
  k : c.K%131072=7
  s : c.S%131072=65537
  hk : c.K≤2^b
  h0 : 4*(c.K*c.U+c.K*c.E)<2^b
  h1 : 2^b≤(c.K-4)*c.S
  h2 : 4*(c.K*c.S)<5*2^b

def Centro (c : Codigo A Q) (O : Nat) :=
  ∀ {u v z}, parte c.K u → c.valida v → c.valida z →
    ((localiza c u v z &&& O)=0 ↔ c.valida u ∧ c.o u=c.e v ∧ c.n u=c.s z)

theorem cotas (m : Margen c b L O) : c.K≤c.theta ∧ 16≤c.theta := by
  have hb := m.hb
  have hl := m.hl
  have hi := (tam (show b+1≤L by omega) m.ho).1
  rw [m.ht]
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤L by omega)
  have k := m.hk
  have : 16≤2^b := Nat.pow_le_pow_right (n:=2) (by decide) (show 4≤b by omega)
  omega

theorem bajo (m : Margen c b L O) (hu : parte c.K u) (hv : parte c.K v) :
    4*horizontal c u v<2^b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add
    (Nat.mul_le_mul_right c.U hu.1) (Nat.mul_le_mul_right c.E hv.1))) m.h0

theorem paquete (m : Margen c b L O) (hu : parte c.K u) (hv : parte c.K v)
    (hz : parte c.K z) : localiza c u v z < 2^(b+1) := by
  have h := bajo m hu hv
  have j := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right c.S hz.1)) m.h2
  unfold horizontal at h
  unfold localiza
  rw [Nat.pow_succ]
  omega

theorem residuo {K S : Nat} (hk : K%131072=7) (hs : S%131072=65537)
    (hx : K-x=2 ∨ K-x=4) :
    ((x*S)%8=3 ∨ (x*S)%8=5) ∧ (x*S).testBit 16=true := by
  have h : (x*S)%131072=65539 ∨ (x*S)%131072=65541 := by
    rw [Nat.mul_mod,hs]
    have : x%131072=3 ∨ x%131072=5 := by omega
    rcases this with a|a <;> rw [a] <;> decide
  refine ⟨by omega,?_⟩
  have tag := Nat.testBit_mod_two_pow (x*S) 17 16
  change ((x*S)%131072).testBit 16 = _ at tag
  rcases h with e|e <;> rw [e] at tag <;> simp only [Nat.lt_succ_self,decide_true,Bool.true_and,show Nat.testBit 65539 16=true by decide,show Nat.testBit 65541 16=true by decide] at tag <;> simp_all

theorem marca (m : Margen c b L O) (f : E22.Selector.Fiel c T) (hr : c.theta<2^r) :
    Marca c r b L := by
  have hb := m.hb
  have hl := m.hl
  have h : b+1≤L := by omega
  rw [m.ht] at hr
  refine ⟨hb,hl,grande h m.ho hr,m.bajoU,m.bajoE,bajo m,?_,?_,?_,?_⟩
  · intro x i hx hs
    have e : c.K-x=2 ∨ c.K-x=4 := by rw [f.semilla hx hs];cases i <;> decide
    exact ⟨Nat.le_trans m.h1 (Nat.mul_le_mul_right c.S (by omega)),
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right c.S (f.sub hx).1)) m.h2,
      residuo m.k m.s e⟩
  · intro i hi hj hk
    rw [m.ht,bits h m.ho hr,ite_eq_right (show ¬i≤b by omega),decide_eq_true ⟨hj,hk⟩]
  · rw [m.ht,bits h m.ho hr,ite_eq_left (show 14≤b by omega),m.m14]
  · rw [m.ht,bits h m.ho hr,ite_eq_left (show 15≤b by omega),m.m15]

theorem prueba (m : Margen c b L O) (f : E22.Selector.Fiel c T) (hr : c.theta<2^r) :
    Prueba c (2^r) ↔ Centro c O := by
  have hl := m.hl
  have h : b+1≤L := by omega
  rw [m.ht] at hr
  have eq {u v z} (hu : parte c.K u) (hv : c.valida v) (hz : c.valida z) :
      localiza c u v z &&& (2^r-c.theta) = localiza c u v z &&& O := by
    rw [m.ht]
    exact recorta h m.ho hr (paquete m hu (f.sub hv) (f.sub hz))
  constructor
  · intro p u v z hu hv hz
    rw [←eq hu hv hz]
    exact p.reconoce hu hv hz
  · intro p
    constructor
    · intro u v z hu hv hz
      have g := grande h m.ho hr
      exact Nat.lt_of_lt_of_le (paquete m hu (f.sub hv) (f.sub hz))
        (Nat.pow_le_pow_right (by decide) (by omega))
    · intro u v z hu hv hz
      rw [eq hu hv hz]
      exact p hu hv hz

open E22.Armonia E22.Puerto E18.Cinta E21.Concreta in
theorem ajuste {d : Clave} (m : Margen d b L O) (f : E22.Selector.Fiel d (tabla M)) :
    Ajuste d ↔ Centro d O := by
  constructor
  · intro p
    have hl := m.hl
    have hr : d.theta<2^(L+2) := by
      rw [m.ht]
      exact Nat.lt_of_le_of_lt (tam (show b+1≤L by omega) m.ho).2
        ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega))
    intro u v z hu hv hz
    exact (prueba m f hr).mp (p _ hr).1 hu hv hz
  · intro p r hr
    exact ⟨(prueba m f hr).mpr p,b,L,marca m f hr⟩

#print axioms cotas
#print axioms paquete
#print axioms residuo
#print axioms marca
#print axioms prueba
#print axioms ajuste
end E23.Bordes
