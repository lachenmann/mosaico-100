import Std

/-!
MOSAICO-96, §6. Lectura de la palabra transportada.
El orden de las listas empieza en el bit menos significativo.
El par (f,c) contiene el bit f y la mitad de la cifra par de C.
-/
namespace Mosaico96

def valor : List (Int × Int) → Int
  | [] => 0
  | (f,_) :: xs => f + 2 * valor xs

def residuo (R : Int) : List (Int × Int) → Int
  | [] => 0
  | (f,c) :: xs => 4 - 2*f + 2*c - R*c + R * residuo R xs

def admisibles (R : Int) : List (Int × Int) → Prop
  | [] => True
  | (f,c) :: xs => (0 ≤ f ∧ f ≤ 1) ∧ (0 ≤ c ∧ 2*c < R) ∧
                    (xs = [] → f = 0 ∧ c = 0) ∧ admisibles R xs

/-- La identidad del último acarreo tardío es imposible. Aquí 2v < 2^l
    expresa que el bit alto del sufijo vale cero. -/
theorem excluye_tardio {R v c : Int} {r l : Nat}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat))
    (hc : 0 ≤ c ∧ c ≤ 3) (hv : 0 ≤ v ∧ 2*v < ↑(2^l : Nat))
    (he : R + c + 2*v + 2 = 4 * ↑(2^l : Nat)) : False := by
  by_cases h : r ≤ l+1
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ] at hle
    omega
  have hge := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+2 ≤ r by omega)
  rw [Nat.pow_succ, Nat.pow_succ] at hge
  omega

/-- Un acarreo seguido de otro exigiría c ≤ 3 para la primera de las dos
    columnas. La propia primera columna lo impide. z es el valor de la
    cifra anterior menos su acarreo, con z = -d al comenzar. -/
theorem anterior_cero {R c z f k : Int} {r : Nat}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat)) (hz : -R < 2*z)
    (hc : c ≤ 3) (hf : 0 ≤ f) (hk : 0 ≤ k ∧ k ≤ 1)
    (col : 4 + 2*c = z + 2*f + R*k) : k = 0 := by
  have hs : 5 ≤ r := by
    by_cases h : r ≤ 4
    · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      change 2^r ≤ 16 at hle
      omega
    omega
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  change 32 ≤ 2^r at hle
  by_cases h : k = 1
  · rw [h,Int.mul_one] at col
    omega
  omega

/-- La identidad global decide tanto el radio como el dato. -/
theorem identidad_global {R d v : Int} {r w : Nat}
    (hr : R = ↑(2^r : Nat)) (hd : 0 < d ∧ 2*d < R)
    (hv : 0 ≤ v ∧ v < ↑(2^w : Nat))
    (he : d = R - 4 * ↑(2^w : Nat) + 2 + 2*v) :
    r = w+2 ∧ d = 2*v+2 := by
  by_cases h : r ≤ w+1
  · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [Nat.pow_succ] at hle
    omega
  by_cases k : w+3 ≤ r
  · have hge := Nat.pow_le_pow_right (by decide : 0 < 2) k
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ] at hge
    omega
  have e : r = w+2 := by omega
  rw [e, Nat.pow_succ, Nat.pow_succ] at hr
  omega

/-- Se retira la primera columna. La cola comienza en c−k, que siempre
    es no negativo. Una inducción desde el extremo alto excluye todos los
    acarreos en sufijos con dato inicial no negativo. -/
private theorem invariante {R z q : Int} {r : Nat} {xs : List (Int × Int)}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat))
    (hz : -R < 2*z ∧ 2*z < R) (hn : xs = [] → z = 0)
    (ha : admisibles R xs) (hc : residuo R xs = z + R^xs.length * q) :
    0 ≤ valor xs ∧
    (xs ≠ [] → 2*valor xs + 2 ≤ ↑(2^xs.length : Nat)) ∧
    (0 ≤ z → z + 2*valor xs + 4 = 4 * ↑(2^xs.length : Nat)) ∧
    (z < 0 → R + z + 2*valor xs + 2 = 4 * ↑(2^xs.length : Nat)) := by
  induction xs generalizing z with
  | nil =>
    have hz0 := hn rfl
    simp [valor,hz0]
  | cons x xs ih =>
    obtain ⟨f,c⟩ := x
    rw [admisibles] at ha
    obtain ⟨bf,bc,ht,ha⟩ := ha
    rw [residuo, List.length_cons, Int.pow_succ,
        Int.mul_comm (R^xs.length) R, Int.mul_assoc] at hc
    let k := c + R^xs.length * q - residuo R xs
    have col : 4 + 2*c = z + 2*f + R*k := by
      dsimp [k]
      rw [Int.mul_sub, Int.mul_add]
      omega
    have bk : 0 ≤ k ∧ k ≤ 1 := by
      constructor
      · by_cases bad : 0 ≤ k
        · exact bad
        have h := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
                    (show 0 ≤ R by omega)
        rw [Int.mul_neg_one] at h
        omega
      · by_cases bad : k ≤ 1
        · exact bad
        have h := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega)
                    (show 0 ≤ R by omega)
        omega
    have hp : 0 ≤ c-k := by
      by_cases h : k = 1
      · rw [h,Int.mul_one] at col
        omega
      omega
    have hz' : -R < 2*(c-k) ∧ 2*(c-k) < R := by omega
    have hn' : xs = [] → c-k = 0 := by
      intro he
      have hh := ht he
      omega
    have hc' : residuo R xs = c-k + R^xs.length * q := by
      dsimp [k]
      omega
    obtain ⟨hv,hs,he,_⟩ := ih hz' hn' ha hc'
    have heq := he hp
    have hbound : 2 * valor ((f,c)::xs) + 2 ≤ ↑(2^((f,c)::xs).length : Nat) := by
      rw [valor,List.length_cons,Nat.pow_succ]
      by_cases h : xs = []
      · have hf := (ht h).1
        subst xs
        simp [valor,hf]
      have := hs h
      omega
    have hpos : 0 ≤ valor ((f,c)::xs) := by rw [valor]; omega
    refine ⟨hpos,fun _ => hbound,?_,?_⟩
    · intro hnonneg
      by_cases h : k = 0
      · rw [h,Int.mul_zero] at col
        rw [valor,List.length_cons,Nat.pow_succ]
        omega
      have hk : k = 1 := by omega
      rw [hk,Int.mul_one] at col
      have e : R + z + 2*valor ((f,c)::xs) + 2 = 4 * ↑(2^((f,c)::xs).length : Nat) := by
        rw [valor,List.length_cons,Nat.pow_succ]
        omega
      exact False.elim (excluye_tardio hR hr (by omega) (by omega) e)
    · intro hneg
      have hk : k = 1 := by
        by_cases h : k = 0
        · rw [h,Int.mul_zero] at col
          omega
        omega
      rw [hk,Int.mul_one] at col
      rw [valor,List.length_cons,Nat.pow_succ]
      omega

/-- Lectura de E11 una vez obtenida la congruencia módulo W y las cifras.
    El cociente q puede tener cualquier signo. -/
theorem lectura_congruencia {R d q : Int} {r : Nat} {xs : List (Int × Int)}
    (hR : 16 < R) (hr : R = ↑(2^r : Nat)) (hd : 0 < d ∧ 2*d < R)
    (hay : xs ≠ []) (ha : admisibles R xs)
    (hc : d + residuo R xs = R^xs.length * q) :
    r = xs.length + 2 ∧ d = 2*valor xs+2 := by
  obtain ⟨hp,hv,_,h⟩ := invariante (q:=q) (z:= -d) hR hr (by omega)
    (by intro he; exact False.elim (hay he)) ha (by omega)
  have hv' := hv hay
  have he := h (by omega)
  exact identidad_global hr hd (by omega) (by omega)

#print axioms excluye_tardio
#print axioms anterior_cero
#print axioms identidad_global
#print axioms lectura_congruencia
end Mosaico96
