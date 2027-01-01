import Armonia22
import Alinea16

namespace E22.Marca
open E22.Cifras E22.Selector E17.Fichas Mosaico96.Enlace
variable {A Q : Type} {T : Tabla A Q} (c : Codigo A Q)

def horizontal (u v : Nat) := u*c.U + v*c.E
def paquete (R v : Nat) (us : List Nat) :=
  suma R us*c.U + (v+R*suma R us)*c.E
def filtro (R x N : Nat) := (x &&& ((R-c.theta)*unos R (N+1)))=0

structure Marca (r b L : Nat) : Prop where
  hb : 17≤b
  hl : 2*b+1<L
  hr : L<r
  bajoU : c.U%65536=0
  bajoE : c.E%65536=0
  bajo : ∀ {u v}, parte c.K u → parte c.K v → 4*horizontal c u v<2^b
  marca : ∀ {x i}, c.valida x → c.s x=.semilla i →
    2^b≤x*c.S ∧ 4*(x*c.S)<5*2^b ∧ ((x*c.S)%8=3 ∨ (x*c.S)%8=5) ∧
     (x*c.S).testBit 16=true
  alta : ∀ i, b<i → i<r → i≠L → (2^r-c.theta).testBit i=true
  m14 : (2^r-c.theta).testBit 14=true
  m15 : (2^r-c.theta).testBit 15=true

variable {c} {R r b L v x u w s n : Nat} {us : List Nat}

theorem separaFiltro (f : Fiel c T) (hr : R=2^r) (g : c.theta<R) :
    filtro c R x (n+1) ↔ ((x%R) &&& (R-c.theta))=0 ∧ filtro c R (x/R) n := by
  have h := f.umbral
  have a : R-c.theta<R := by omega
  unfold filtro
  rw [separa hr,unos,Nat.mul_add _ 1,Nat.mul_one,Nat.mul_left_comm (R-c.theta) R,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt a,Nat.zero_add]

theorem unoFiltro (f : Fiel c T) (hr : R=2^r) (g : c.theta<R)
    (h : filtro c R x n) : ((x%R) &&& (R-c.theta))=0 := by
  cases n with
  | succ n => exact ((separaFiltro f hr g).mp h).1
  | zero =>
    have a := f.umbral
    simp [filtro,unos] at h
    have t := ((separa hr).mp h).1
    rwa [Nat.mod_eq_of_lt (show R-c.theta<R by omega)] at t

theorem partePaquete (c : Codigo A Q) (R v u : Nat) (us : List Nat) :
    paquete c R v (u::us) = horizontal c u v + R*paquete c R u us := by
  simp only [paquete,horizontal,suma,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  ac_rfl

theorem inicio (f : Fiel c T) (hr : R=2^r) (g : c.theta<R)
    (pr : Prueba c R) (hu : parte c.K u) (pa : comp c.K R (u::us)%2=0)
    (h : filtro c R (paquete c R 0 (u::us)+R*x) (us.length+1)) :
    c.valida u ∧ ∃ i, c.s u=.semilla i := by
  have a := unoFiltro f hr g h
  have sm : horizontal c u 0<R := by simpa [localiza,horizontal] using pr.cabe hu f.vacia f.vacia
  rw [Nat.add_mul_mod_self_left,partePaquete,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sm] at a
  have eq : localiza c u 0 0=horizontal c u 0 := by simp [localiza,horizontal]
  rw [←eq,pr.reconoce hu f.vacia f.vacia,f.e0,f.s0] at a
  obtain ⟨ha,ho,hn⟩ := a
  refine ⟨ha,?_⟩
  have nz : c.s u≠.cero := by
    intro hz
    have p := E22.Armonia.par hr (Nat.lt_of_le_of_lt f.umbral g)
    change (c.K-u+R*comp c.K R us)%2=0 at pa
    rw [f.nula ha hn hz,Nat.sub_zero,Nat.add_mod,Nat.mul_mod R,p,Nat.zero_mul,
      Nat.add_zero,Nat.mod_mod,f.impar] at pa
    contradiction
  have k := f.regla ha
  rw [ho,hn] at k
  generalize c.e u=e, c.s u=z at *
  cases k with
  | vacia => contradiction
  | origen i => exact ⟨i,rfl⟩

theorem quita (f : Fiel c T) (hr : R=2^r) (g : c.theta<R)
    (m : Marca c r b L) (hu : lista c.K us) (hv : parte c.K v) (hw : w<us.length)
    (h : filtro c R (paquete c R v us+R^w*x) us.length) :
    ∃ a j js, parte c.K a ∧ parte c.K j ∧
      filtro c R (horizontal c j a + R*paquete c R j js + x) (js.length+1) := by
  induction w generalizing v us with
  | zero =>
    cases us with
    | nil => contradiction
    | cons j js =>
      rw [Nat.pow_zero,Nat.one_mul,partePaquete] at h
      exact ⟨v,j,js,hv,(cabeza.mp hu).1,h⟩
  | succ w ih =>
    cases us with
    | nil => contradiction
    | cons j js =>
      obtain ⟨hj,hjs⟩ := cabeza.mp hu
      have low := m.bajo hj hv
      have p := Nat.pow_le_pow_right (n:=2) (by decide)
        (show b≤r from by have := m.hl; have := m.hr;omega)
      have sm : horizontal c j v < R := by omega
      rw [List.length_cons,separaFiltro f hr g,partePaquete,Nat.pow_succ',Nat.mul_assoc,
        Nat.add_assoc,←Nat.mul_add R] at h
      have k := h.2
      rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt sm,Nat.zero_add] at k
      exact ih hjs hj (by simpa using hw) k

theorem siguiente (m : Marca c r b L) (hs : 16≤s) (R j d : Nat) (js : List Nat) :
    (paquete c R j js + 2^s*d)%65536=0 := by
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le hs
  rw [e,Nat.pow_add,paquete,Nat.add_mod,Nat.add_mod (_*c.U),Nat.mul_mod _ c.U,Nat.mul_mod _ c.E,
    m.bajoU,m.bajoE,Nat.mul_assoc (2^16),show (2:Nat)^16=65536 by decide,Nat.mul_mod_right]
  simp

theorem alinea (f : Fiel c T) (hr : R=2^r) (g : c.theta<R) (m : Marca c r b L)
    (hy : 4*v<2^b) (low : 2^b≤x) (high : 4*x<5*2^b)
    (hv : x%8=3 ∨ x%8=5) (tag : x.testBit 16=true) (hs : s<r)
    {Z : Nat} (hz : 16≤s → Z%65536=0)
    (h : filtro c R (v+2^s*x+R*Z) (n+1)) : s=0 := by
  obtain ⟨a,t⟩ := (separaFiltro f hr g).mp h
  rw [Nat.add_mul_mod_self_left] at a
  have k := unoFiltro f hr g t
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.add_comm _ Z] at k
  subst R
  by_cases hs' : 16≤s
  · exact E16.Selector.alinea m.hb m.hl m.hr hs hy low high hv tag (hz hs')
      m.alta m.m14 m.m15 a k
  have sm : v+2^s*x < 2^r := by
    have g1 := Nat.pow_le_pow_right (n:=2) (by decide) (show s≤16 by omega)
    have g2 := Nat.pow_le_pow_right (n:=2) (by decide)
      (show b+18≤r by have := m.hb;have := m.hl;have := m.hr;omega)
    rw [Nat.pow_add,show (2:Nat)^18=262144 by decide] at g2
    have g3 := Nat.mul_le_mul_right x g1
    rw [show (2:Nat)^16=65536 by decide] at g3
    omega
  exact E16.Selector.alinea (Z:=0) m.hb m.hl m.hr hs hy low high hv tag (by decide)
    m.alta m.m14 m.m15 a (by simp [Nat.div_eq_of_lt sm])

theorem fuerza (f : Fiel c T) (hr : R=2^r) (g : c.theta<R)
    (pr : Prueba c R) (m : Marca c r b L)
    (hu : lista c.K us) (pa : comp c.K R us%2=0)
    (hw : 0<w) (le : w<us.length) (hs : s<r)
    (h : filtro c R (suma R us*(c.U+R*c.E+(R^w*2^s)*c.S)) us.length) : s=0 := by
  have q : suma R us*(c.U+R*c.E+(R^w*2^s)*c.S) =
      paquete c R 0 us+R^w*(2^s*(suma R us*c.S)) := by
    rw [paquete,Nat.zero_add,Nat.mul_add,Nat.mul_add]
    ac_rfl
  rw [q] at h
  obtain ⟨a,j,js,ha,hj,ht⟩ := quita f hr g m hu cero le h
  cases us with
  | nil => contradiction
  | cons u us =>
    have aux : ∃ i, w=i+1 := ⟨w-1,by omega⟩
    obtain ⟨i,rfl⟩ := aux
    rw [Nat.pow_succ',Nat.mul_assoc] at h
    obtain ⟨val,b0,hb0⟩ := inicio f hr g pr (cabeza.mp hu).1 pa h
    obtain ⟨low,high,hv,tag⟩ := m.marca val hb0
    have eq : horizontal c j a + R*paquete c R j js + 2^s*(suma R (u::us)*c.S) =
        horizontal c j a + 2^s*(u*c.S) + R*(paquete c R j js+2^s*(suma R us*c.S)) := by
      rw [suma,Nat.add_mul,Nat.mul_add,Nat.mul_add]
      ac_rfl
    rw [eq] at ht
    exact alinea f hr g m (m.bajo hj ha) low high hv tag hs
      (fun k => siguiente m k _ _ _ _) ht

#print axioms fuerza
#print axioms separaFiltro
#print axioms inicio
#print axioms quita
#print axioms siguiente
#print axioms alinea
end E22.Marca
