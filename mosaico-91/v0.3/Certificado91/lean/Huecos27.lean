import Orden15
namespace E27.Terminal
set_option maxHeartbeats 1800000

theorem orden {x y z : Int} (hx : 0<x) (hy : 1<y) (hz : 0<z)
    (h : z*z=1+(x*x-1)*(y*y)) : x<y := by
  have r : z.toNat*z.toNat+y.toNat*y.toNat=1+(x.toNat*y.toNat)*(x.toNat*y.toNat) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
      Int.toNat_of_nonneg (by omega : 0≤x),Int.toNat_of_nonneg (by omega : 0≤y),
      Int.toNat_of_nonneg (by omega : 0≤z)]
    rw [h]
    grind
  have := Etapa15.orden (show 1<y.toNat by omega) r
  omega

theorem sube {x y : Int} (hx : 0<x) (hy : 0<y) : x≤x*y := by
  have h := Int.mul_le_mul_of_nonneg_left (show 1≤y by omega) (show 0≤x by omega)
  rwa [Int.mul_one] at h

theorem cotas {x y z : Int} (hx : 0<x) (hy : 1<y) (hz : 0<z) :
    3≤(x+y)*(x+y)-1 ∧ 2<(x+y-1)*(((x+y)*(x+y)-1)*(z*z)) ∧
    0<(4*x)*y-1 := by
  have h0 : 3≤x+y := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left h0 (show 0≤x+y by omega)
  rw [Int.mul_comm (x+y) 3] at h1
  have h2 := sube (show 0<(x+y)*(x+y)-1 by omega) (Int.mul_pos hz hz)
  have h3 := sube (show 0<((x+y)*(x+y)-1)*(z*z) by omega) (show 0<x+y-1 by omega)
  rw [Int.mul_comm _ (x+y-1)] at h3
  have h4 := sube (show 0<4*x by omega) (show 0<y by omega)
  omega

#print axioms orden
#print axioms cotas
end E27.Terminal
