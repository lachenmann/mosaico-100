import Std

namespace H11.Rangos

/-- Cotas previas a interpretar los dígitos. Todos los hilos viven en los enteros. -/
theorem bloquesPrevios (B H N T R M Z X : Int)
    (hH : 0 < H) (hB : B = 2*H) (hT : 0 < T) (hR : 0 < R)
    (tam : N = B*T) (rect : R*(B-1) = N-1)
    (m0 : 0 ≤ M) (mK : M ≤ R-T) (z0 : 0 ≤ Z) (zK : Z ≤ R-T)
    (x0 : 0 ≤ X) (xN : X < N) :
    0 ≤ M ∧ M < N ∧ 0 ≤ N-1-(R-T) ∧ N-1-(R-T) < N ∧
    0 ≤ X ∧ X < N ∧ 0 ≤ H*R ∧ H*R < N ∧
    0 ≤ (B-1)*Z ∧ (B-1)*Z < N := by
  have hb : 0 ≤ B-1 := by omega
  have fac : H ≤ B-1 := by omega
  have alt := Int.mul_le_mul_of_nonneg_right fac (Int.le_of_lt hR)
  have pos := Int.mul_nonneg (Int.le_of_lt hH) (Int.le_of_lt hR)
  have low := Int.mul_nonneg hb z0
  have span := Int.mul_le_mul_of_nonneg_left zK hb
  have id : (B-1)*(R-T) = T-1 := by
    rw [Int.mul_sub, Int.mul_comm (B-1) R, rect, Int.sub_mul, Int.one_mul, ←tam]
    omega
  have tN : T ≤ N := by
    have ht := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ B by omega) (Int.le_of_lt hT)
    omega
  have rN : R ≤ N-1 := by
    have hr := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ B-1 by omega) (Int.le_of_lt hR)
    rw [Int.mul_one,rect] at hr
    exact hr
  rw [Int.mul_comm (B-1) R,rect] at alt
  omega

/-- Horner conserva la no negatividad con la misma base y el mismo orden que el prefijo. -/
theorem horner (N : Int) (hN : 0 ≤ N) (bloques : List Int)
    (hb : ∀ x ∈ bloques, 0 ≤ x) (s : Int) (hs : 0 ≤ s) :
    0 ≤ bloques.foldl (fun a x => a*N+x) s := by
  induction bloques generalizing s with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (fun a ha => hb a (List.mem_cons_of_mem x ha)) _
      (Int.add_nonneg (Int.mul_nonneg hs hN) (hb x (by simp)))

#print axioms bloquesPrevios
#print axioms horner
end H11.Rangos
