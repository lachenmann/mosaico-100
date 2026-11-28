import B4

namespace H100.B4

structure Aux where
  a : Int
  w : Int
  y : Int
  u : Int
  v : Int
  b : Int
  s : Int
  t : Int
  h : Int
  i : Int
  j : Int
  q : Int
  r : Int
  f : Int
  U : Int
  V : Int
  H : Int
  G : Int
  J : Int
  pos : Int
  neg : Int

def Aux.positivos (v : Aux) : Prop :=
  (0<v.a ∧ 0<v.w ∧ 0<v.y ∧ 0<v.U ∧ 0<v.V ∧ 0<v.H ∧ 0<v.G ∧ 0<v.J ∧ 0<v.pos ∧ 0<v.neg) ∧
  (0<v.u ∧ 0<v.v ∧ 0<v.b ∧ 0<v.s ∧ 0<v.t ∧ 0<v.h ∧ 0<v.i ∧ 0<v.j ∧ 0<v.q ∧ 0<v.r ∧ 0<v.f)

-- Inicio de la transcripción reproducible.
def aceptaEntera (x z n : Int) (v : Aux) : Prop :=
  let g01 : Int := v.a * v.a
  let g02 : Int := g01 - 1
  let g03 : Int := v.y * v.y
  let g04 : Int := g02 * g03
  let g05 : Int := g04 + 1
  let g06 : Int := v.w * v.w
  let g07 : Int := v.v * v.v
  let g08 : Int := g02 * g07
  let g09 : Int := g08 + 1
  let g10 : Int := v.u * v.u
  let g11 : Int := v.b * v.b
  let g12 : Int := g11 - 1
  let g13 : Int := v.t * v.t
  let g14 : Int := g12 * g13
  let g15 : Int := g14 + 1
  let g16 : Int := v.s * v.s
  let g17 : Int := 2 * v.y
  let g18 : Int := g17 * v.y
  let g19 : Int := g18 * v.h
  let g20 : Int := v.u * v.i
  let g21 : Int := g20 + v.a
  let g22 : Int := g17 * v.j
  let g23 : Int := g22 + 1
  let g24 : Int := v.u * v.q
  let g25 : Int := g24 + v.y
  let g26 : Int := g17 * v.r
  let g27 : Int := g26 + n
  let g28 : Int := v.y - n
  let g29 : Int := g28 + 1
  let g30 : Int := n * x
  let g31 : Int := g30 + 1
  let g32 : Int := g31 * g31
  let g33 : Int := g32 - 1
  let g34 : Int := v.V * v.V
  let g35 : Int := g33 * g34
  let g36 : Int := g35 + 1
  let g37 : Int := v.U * v.U
  let g38 : Int := n * v.H
  let g39 : Int := x * x
  let g40 : Int := 2 * x
  let g41 : Int := g40 * v.a
  let g42 : Int := g41 - g39
  let g43 : Int := g42 - 1
  let g44 : Int := g43 - v.U
  let g45 : Int := g43 - z
  let g46 : Int := x - v.a
  let g47 : Int := g46 * v.y
  let g48 : Int := v.w + g47
  let g49 : Int := g48 - z
  let g50 : Int := v.pos - v.neg
  let g51 : Int := g43 * g50
  v.positivos ∧
  g05 = g06 ∧
  g09 = g10 ∧
  g15 = g16 ∧
  g19 = v.v ∧
  g21 = v.b ∧
  g23 = v.b ∧
  g25 = v.t ∧
  g27 = v.t ∧
  g29 = v.f ∧
  g36 = g37 ∧
  g38 = v.V ∧
  g44 = v.G ∧
  g45 = v.J ∧
  g49 = g51
-- Fin de la transcripción reproducible.
def acepta (x z : Int) (n : Nat) (v : Aux) : Prop := aceptaEntera x z (n:Int) v

theorem lectura (x z : Int) (n : Nat) :
    (∃ v : Aux, acepta x z n v) ↔ Nonempty (Potencia x n z) := by
  constructor
  · rintro ⟨v,h⟩
    rcases h with ⟨⟨pA,pI⟩,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩
    let idx : Indice v.a n v.w v.y := ⟨v.u,v.v,v.b,v.s,v.t,v.h,v.i,v.j,v.q,v.r,v.f,
      pI,by unfold D; grind,by unfold D; grind,
      by unfold D; grind,h4.symm,by grind,by grind,
      by grind,by grind,h9.symm⟩
    refine ⟨⟨v.a,v.w,v.y,v.U,v.V,v.H,v.G,v.J,v.pos,v.neg,pA,idx,?_,h11.symm,?_,?_,?_⟩⟩
    · unfold D; grind
    · unfold M; grind
    · unfold M; grind
    · unfold M; grind
  · rintro ⟨p⟩
    let i := p.ind
    let v : Aux := ⟨p.a,p.w,p.y,i.u,i.v,i.b,i.s,i.t,i.h,i.i,i.j,i.q,i.r,i.f,
      p.uC,p.vC,p.hc,p.g,p.j,p.pos,p.neg⟩
    refine ⟨v, ?_⟩
    dsimp only [acepta,aceptaEntera,v]
    refine ⟨⟨p.dom,i.dom⟩,?_,?_,?_,i.e4.symm,?_,?_,?_,?_,i.e9.symm,?_,p.e11.symm,?_,?_,?_⟩
    · have h := i.e1; unfold D at h; grind
    · have h := i.e2; unfold D at h; grind
    · have h := i.e3; unfold D at h; grind
    · grind only [i.e5]
    · grind only [i.e6]
    · grind only [i.e7]
    · grind only [i.e8]
    · have h := p.e10; unfold D at h; grind
    · have h := p.e12; unfold M at h; grind
    · have h := p.e13; unfold M at h; grind
    · have h := p.e14; unfold M at h; grind

theorem dag_iff (x z : Int) (n : Nat) (hx : 0<x) (hn : 0<n) (hz : 0<z) :
    (∃ v : Aux, acepta x z n v) ↔ z=x^n :=
  (lectura x z n).trans (b4_iff x z n hx hn hz)

theorem dag_entero_iff (x n z : Int) (hx : 0<x) (hn : 0<n) (hz : 0<z) :
    (∃ v : Aux, aceptaEntera x z n v) ↔ z=x^n.toNat := by
  have he : (n.toNat:Int)=n := by omega
  simpa only [acepta,he] using dag_iff x z n.toNat hx (by omega) hz

#print axioms dag_iff
#print axioms dag_entero_iff
end H100.B4

