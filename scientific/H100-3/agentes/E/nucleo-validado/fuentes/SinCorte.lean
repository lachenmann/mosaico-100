import Pell117

namespace H100.H117.SinCorte

open H100.B4 H100.H22B

def t := X 5 8
def h := Y 5 8
def w := X t 4
def P := Y t 4
def A := t+P
def x := X A 4
def y := Y A 4
def U := X A 18
def V := Y A 18
def M := 4*t*P-1
def R := (t-P)*V+U
def T := R%M

/-- a=b=1, J=2. La guarda, ambas divisibilidades, el punto corto,
    el resto y los dos márgenes coexisten con un bit común. -/
theorem obstruccion :
    (1 &&& 1 : Nat) ≠ 0 ∧ 0<t ∧ 0<h ∧ t*t-1=(4*6)*(h*h) ∧
    0<h/8 ∧ h=4*(2*(h/8)) ∧ Norma t w P ∧ 0<P/4 ∧ P=4*(P/4) ∧
    0<y/P ∧ y=P*(y/P) ∧ Nonempty (H100.H117.Ancla A 4 x y) ∧
    0<U ∧ 0<V ∧ Norma A U V ∧ 0<(V-2)/4 ∧ V=2+4*((V-2)/4) ∧
    0<R/M ∧ R=M*(R/M)+T ∧ 0<T/2 ∧ T=2*(T/2) ∧
    0<3*T-M ∧ 0<2*T-(3*T-M) ∧ x≤V := by
  have hA : 2≤A := by decide
  have anc := H100.H117.completo A 4 hA (by decide)
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,normal t 4,
    by decide,by decide,by decide,by decide,anc,by decide,by decide,normal A 18,
    by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms obstruccion
end H100.H117.SinCorte
