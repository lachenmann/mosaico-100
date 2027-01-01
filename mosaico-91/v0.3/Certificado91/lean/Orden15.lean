import Std
namespace Etapa15

/-- Positividad exigida por A080 y A083, sin usar las constantes de la tabla. -/
theorem orden {x y z : Nat} (hy : 1<y) (hz : z*z+y*y=1+(x*y)*(x*y)) : x<y := by
  apply Classical.byContradiction
  intro h
  have hy2 : 1<y*y := by
    have : 2*2≤y*y := Nat.mul_le_mul hy hy
    omega
  have hle := Nat.mul_le_mul_right y (show y≤x by omega)
  have hlt : z<x*y := by
    apply Classical.byContradiction
    intro hh
    have a : x*y ≤ z := by omega
    have := Nat.mul_le_mul a a
    omega
  have h1 : z+1≤x*y := by omega
  have h2 := Nat.mul_le_mul h1 h1
  have h3 := Nat.mul_le_mul_right (x*y) h1
  have h4 := Nat.mul_le_mul_left z h1
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at h2 h3 h4
  omega
#print axioms orden
end Etapa15
