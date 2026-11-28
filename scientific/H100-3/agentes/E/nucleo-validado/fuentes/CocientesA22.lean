import B22Residuos

namespace H22.CocientesA
open H100.B4 H100.H2B H100.H22B

/-- La misma equivalencia elimina las dos antiguas cotas explícitas. -/
theorem cota (a r w y n z q : Int) (ha : 2≤a) (hr : 2≤r) (hn : 2≤n) (an : n≤a)
    (hw : 0<w) (hy : 0<y) (norm : Norma a w y) (modulo : r<M a r)
    (hz : 0<z) (lim : z<M a r) (eq : w+(r-a)*y=M a r*q+z) : n≤y ↔ 0<q := by
  obtain ⟨i,hi,wi,yi⟩ := indicePos ha hw hy norm
  have vv : R a r i=w+(r-a)*y := by rw [R,wi,yi]
  constructor
  · intro bound
    have i2 : 2≤i := by
      by_cases h : i=1
      · rw [h] at yi
        simp [YS] at yi
        omega
      · omega
    have gt := supera a r i ha hr i2
    rw [vv,eq] at gt
    exact cociente_pos (show 0<M a r*q by omega) (by omega) rfl
  · intro qp
    have ge := Int.mul_le_mul_of_nonneg_left (show 1≤q by omega) (show 0≤M a r by omega)
    have i2 : 2≤i := by
      by_cases h : i=1
      · rw [h] at vv
        simp [R,XS,YS] at vv
        grind
      · omega
    have g := monoY a ha (show 2≤i from i2)
    rw [yi] at g
    simp [XS,YS] at g
    omega

theorem bordes (r s t y : Int) :
    let b := r*(4*s-1)-(4*t)*y
    let err := 2*t*y-r*(2*s-1)
    b=r-2*err ∧ 2*r-b=r+2*err := by dsimp only; constructor <;> grind

#print axioms cota
#print axioms bordes
end H22.CocientesA
