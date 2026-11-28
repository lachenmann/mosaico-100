import Std

namespace H100.EXP01

/- Coeficientes de (1+X)^n por su regla de multiplicación por (1+X). -/
def coef : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => coef n k + coef n (k+1)

theorem coef_cero (n : Nat) : coef n 0 = 1 := by cases n <;> rfl

theorem cota (n k : Nat) : coef n k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp [coef]
  | succ n ih =>
    cases k with
    | zero => simp [coef_cero]; exact Nat.two_pow_pos _
    | succ k =>
      simp only [coef, Nat.pow_succ]
      have h := ih k
      have h' := ih (k+1)
      omega

/- Cocientes parciales de la fila de Pascal evaluada en B. -/
def cola (B : Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | n+1, 0 => (B+1) * cola B n 0
  | n+1, k+1 => cola B n k + cola B n (k+1)

theorem valor (B n : Nat) : cola B n 0 = (B+1)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cola, ih, Nat.pow_succ, Nat.mul_comm]

theorem separacion (B n k : Nat) : cola B n k = coef n k + B * cola B n (k+1) := by
  induction n generalizing k with
  | zero => cases k <;> simp [cola, coef]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [coef_cero] at h
      simp only [cola, coef, Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    | succ k =>
      have h := ih k
      have h' := ih (k+1)
      simp only [cola, coef, Nat.mul_add]
      omega

theorem cociente (B n k : Nat) (hB : 2^n < B) :
    (B+1)^n / B^k = cola B n k := by
  induction k with
  | zero => simp [valor]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, separacion B n k]
    have h := Nat.lt_of_le_of_lt (cota n k) hB
    simp [Nat.add_mul_div_left, Nat.div_eq_of_lt h, Nat.lt_of_le_of_lt (Nat.zero_le _) h]

theorem digito (B n k : Nat) (hB : 2^n < B) :
    ((B+1)^n / B^k) % B = coef n k := by
  rw [cociente B n k hB, separacion]
  have h := Nat.lt_of_le_of_lt (cota n k) hB
  simp [Nat.add_mod, Nat.mod_eq_of_lt h]

/- Al duplicar una fila se anulan módulo 2 los coeficientes impares. -/
theorem duplicacion (n k : Nat) :
    coef (2*n) (2*k) % 2 = coef n k % 2 ∧ coef (2*n) (2*k+1) % 2 = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp [Nat.mul_succ, coef]
  | succ n ih =>
    cases k with
    | zero =>
      have h := (ih 0).2
      simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
      simp only [coef_cero, Nat.mul_succ, Nat.add_succ, coef]
      refine ⟨trivial, ?_⟩
      change (1 + (1 + coef (2*n) 1)) % 2 = 0
      omega
    | succ k =>
      have ⟨h₀,h₁⟩ := ih k
      have ⟨h₂,h₃⟩ := ih (k+1)
      simp only [Nat.mul_succ, Nat.add_succ, Nat.add_zero] at h₂ h₃ ⊢
      simp only [coef]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd] at *
      omega

theorem fila_impar (n k : Nat) :
    coef (2*n+1) (2*k) % 2 = coef n k % 2 ∧
    coef (2*n+1) (2*k+1) % 2 = coef n k % 2 := by
  have ⟨h₀,h₁⟩ := duplicacion n k
  constructor
  · cases k with
    | zero => simp [coef_cero]
    | succ k =>
      have h := (duplicacion n k).2
      simp only [Nat.mul_succ, Nat.add_succ, Nat.add_zero] at h₀ ⊢
      simp only [coef]
      simp only [Nat.succ_eq_add_one] at *
      omega
  · simp only [coef]; omega

def disjuntos (a b : Nat) : Prop :=
  ∀ i, a.testBit i = false ∨ b.testBit i = false

theorem dividir_bits (a b : Nat) : disjuntos a b ↔
    (a%2 = 0 ∨ b%2 = 0) ∧ disjuntos (a/2) (b/2) := by
  constructor
  · intro h
    have h₀ := h 0
    simp [Nat.testBit_zero] at h₀
    exact ⟨by omega, fun i => by simpa only [Nat.testBit_succ] using h (i+1)⟩
  · rintro ⟨h₀, h⟩ i
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ i => simpa only [Nat.testBit_succ] using h i

theorem paridad (a b : Nat) : coef (a+b) a % 2 = 1 ↔ disjuntos a b := by
  by_cases hz : a+b = 0
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [disjuntos, coef]
  · let u := a/2
    let v := b/2
    have ht : u+v < a+b := by dsimp [u,v]; omega
    have ih := paridad u v
    rw [dividir_bits]
    change _ ↔ (_ ∨ _) ∧ disjuntos u v
    have ha' : a = 2*u + a%2 := (Nat.div_add_mod a 2).symm
    have hb' : b = 2*v + b%2 := (Nat.div_add_mod b 2).symm
    by_cases ha : a%2 = 0 <;> by_cases hb : b%2 = 0
    · simp only [ha, true_or, true_and]
      rwa [show a+b = 2*(u+v) by omega, show a = 2*u by omega,
        (duplicacion (u+v) u).1]
    · simp only [ha, true_or, true_and]
      rwa [show a+b = 2*(u+v)+1 by omega, show a = 2*u by omega,
        (fila_impar (u+v) u).1]
    · simp only [hb, or_true, true_and]
      rwa [show a+b = 2*(u+v)+1 by omega, show a = 2*u+1 by omega,
        (fila_impar (u+v) u).2]
    · simp only [ha, hb, or_self, false_and, iff_false]
      rw [show a+b = 2*(u+v+1) by omega, show a = 2*u+1 by omega,
        (duplicacion (u+v+1) u).2]
      decide
termination_by a+b

theorem mascara (a b : Nat) : disjuntos a b ↔ a &&& b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rcases h i with hi | hi <;> simp [Nat.testBit_and, hi]
  · intro h i
    have hi := congrArg (fun t : Nat => t.testBit i) h
    have hh : a.testBit i = true → b.testBit i = false := by
      simpa [Nat.testBit_and] using hi
    cases ha : a.testBit i with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hh ha)

def Extraccion (B H V : Nat) : Prop := ∃ q r s : Nat,
  H = V * (B*q + (2*s+1)) + r ∧ r < V ∧ 2*s+1 < B

theorem extraer (B H V : Nat) (hb : 0 < B) (hv : 0 < V) :
    Extraccion B H V ↔ ((H / V) % B) % 2 = 1 := by
  constructor
  · rintro ⟨q,r,s,h,hr,hs⟩
    rw [h, Nat.add_comm (V * _) r, Nat.add_mul_div_left _ _ hv,
      Nat.div_eq_of_lt hr, Nat.zero_add, Nat.add_comm (B*q), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hs]
    omega
  · intro impar
    let t := (H / V) % B
    have ht : 2*(t/2)+1 = t := by change t%2 = 1 at impar; omega
    refine ⟨(H/V)/B,H%V,t/2,?_,Nat.mod_lt _ hv,?_⟩
    · rw [ht]
      change H = V*(B*((H/V)/B)+(H/V)%B) + H%V
      rw [Nat.div_add_mod, Nat.div_add_mod]
    · rw [ht]; exact Nat.mod_lt _ hb

/- Comparaciones exteriores sobre ℤ, tal como las construye DAG.disjoint.
   q+1, r+1, s+1, u+1 y v+1 recorren exactamente las hojas positivas. -/
def PuertasDigito (B H V : Nat) : Prop := ∃ q r s u v : Nat,
  let Q : Int := ↑(q+1) - 1
  let R : Int := ↑(r+1) - 1
  let S : Int := ↑(s+1) - 1
  let t := 2*S+1
  (V : Int) - R = ↑(u+1) ∧ (B : Int) - t = ↑(v+1) ∧
  (H : Int) = (V : Int) * ((B : Int)*Q + t) + R

theorem desplazar (x : Nat) : (↑(x+1) : Int) - 1 = ↑x := by omega

theorem puertas_digito (B H V : Nat) : PuertasDigito B H V ↔ Extraccion B H V := by
  simp only [PuertasDigito, desplazar, Extraccion]
  constructor
  · rintro ⟨q,r,s,u,v,hu,hv,he⟩
    refine ⟨q,r,s,?_,by omega,by omega⟩
    exact Int.ofNat_inj.mp (by simpa using he)
  · rintro ⟨q,r,s,he,hr,hs⟩
    refine ⟨q,r,s,V-r-1,B-(2*s+1)-1,by omega,by omega,?_⟩
    have hi := congrArg (fun x : Nat => (x : Int)) he
    simpa using hi

/- P es la interfaz del subcircuito de potencia, sobre entradas positivas.
   Se conserva B como salida porque el compilador también la usa en REG-D3. -/
def Puertas (P : Nat → Nat → Nat → Prop) (a b B : Nat) : Prop :=
  ∃ H V : Nat, 0 < B ∧ 0 < H ∧ 0 < V ∧
    P 2 (a+b+1) B ∧ P (B+1) (a+b+1) ((B+1)*H) ∧
    P B (a+1) (B*V) ∧ PuertasDigito B H V

theorem EXP01 (P : Nat → Nat → Nat → Prop)
    (pot : ∀ x n z : Nat, 0 < x → 0 < n → 0 < z → (P x n z ↔ z = x^n))
    (a b B : Nat) : Puertas P a b B ↔ B = 2^(a+b+1) ∧ a &&& b = 0 := by
  have hbase := Nat.two_pow_pos (a+b+1)
  have ancho : 2^(a+b) < 2^(a+b+1) := by
    rw [Nat.pow_succ]; have h := Nat.two_pow_pos (a+b); omega
  constructor
  · rintro ⟨H,V,hB,hH,hV,eB,eH,eV,ext⟩
    have hbase_eq := (pot _ _ _ (by decide) (by omega) hB).mp eB
    have HH := (pot _ _ _ (Nat.succ_pos B) (by omega)
      (Nat.mul_pos (Nat.succ_pos B) hH)).mp eH
    have VV := (pot _ _ _ hB (by omega) (Nat.mul_pos hB hV)).mp eV
    rw [Nat.pow_succ, Nat.mul_comm _ (B+1)] at HH
    rw [Nat.pow_succ, Nat.mul_comm _ B] at VV
    have hH' := Nat.mul_left_cancel (Nat.succ_pos B) HH
    have hV' := Nat.mul_left_cancel hB VV
    have impar := (extraer B H V hB hV).mp ((puertas_digito B H V).mp ext)
    rw [hH', hV', digito B (a+b) a (hbase_eq ▸ ancho)] at impar
    exact ⟨hbase_eq, (mascara a b).mp ((paridad a b).mp impar)⟩
  · rintro ⟨rfl, sinBits⟩
    let G := 2^(a+b+1)
    have hG : 0 < G := hbase
    have hH := @Nat.pow_pos (G+1) (a+b) (Nat.succ_pos G)
    have hV := @Nat.pow_pos G a hG
    refine ⟨(G+1)^(a+b),G^a,hG,hH,hV,?_,?_,?_,?_⟩
    · exact (pot _ _ _ (by decide) (by omega) hG).mpr rfl
    · apply (pot _ _ _ (Nat.succ_pos G) (by omega) (Nat.mul_pos (Nat.succ_pos G) hH)).mpr
      rw [Nat.pow_succ, Nat.mul_comm]
    · apply (pot _ _ _ hG (Nat.succ_pos a) (Nat.mul_pos hG hV)).mpr
      rw [Nat.pow_succ, Nat.mul_comm]
    · apply (puertas_digito G _ _).mpr
      apply (extraer G _ _ hG hV).mpr
      rw [digito G (a+b) a ancho]
      exact (paridad a b).mpr ((mascara a b).mpr sinBits)

theorem EXP01_potencias (a b B : Nat) :
    Puertas (fun x n z => z = x^n) a b B ↔ B = 2^(a+b+1) ∧ a &&& b = 0 :=
  EXP01 _ (by intros; rfl) a b B

theorem EXP01_existencia (a b : Nat) :
    (∃ B, Puertas (fun x n z => z = x^n) a b B) ↔ a &&& b = 0 := by
  constructor
  · rintro ⟨B,h⟩
    exact ((EXP01_potencias a b B).mp h).2
  · intro h
    exact ⟨_, (EXP01_potencias a b _).mpr ⟨rfl,h⟩⟩

#print axioms EXP01
#print axioms EXP01_existencia

end H100.EXP01
