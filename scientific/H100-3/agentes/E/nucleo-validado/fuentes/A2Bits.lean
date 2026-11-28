import EXP01

namespace H2.A2
open H100.EXP01

theorem cotaEstricta (n k : Nat) (hn : 0 < n) : coef n k < 2^n := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => decide
      | succ k =>
        change coef 0 k + 0 < 2
        have h := cota 0 k
        simp at h
        omega
    | succ n =>
      cases k with
      | zero => rw [coef_cero, Nat.pow_succ]; have h := Nat.two_pow_pos (n+1); omega
      | succ k =>
        rw [Nat.pow_succ]
        change coef (n+1) k + coef (n+1) (k+1) < 2^(n+1) * 2
        have h := ih k (by omega)
        have h' := ih (k+1) (by omega)
        omega

theorem cocienteExacto (n a : Nat) (hn : 0 < n) :
    ((2^n)+1)^n / (2^n)^a = cola (2^n) n a := by
  induction a with
  | zero => simp [valor]
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, separacion]
    simp [Nat.add_mul_div_left, Nat.div_eq_of_lt (cotaEstricta n k hn), Nat.two_pow_pos]

def Incl (a n : Nat) : Prop := ∀ i, a.testBit i = true → n.testBit i = true

theorem inclCero (a : Nat) : Incl a 0 ↔ a = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    cases eq : a.testBit i with
    | false => simp
    | true => simpa using h i eq
  · intro h
    subst a
    exact fun _ z => z

theorem inclMitad (a n : Nat) : Incl a n ↔
    (a % 2 = 1 → n % 2 = 1) ∧ Incl (a/2) (n/2) := by
  constructor
  · intro h
    refine ⟨?_,?_,⟩
    · have hi := h 0
      simp [Nat.testBit_zero] at hi
      omega
    · intro i hi
      simpa only [Nat.testBit_succ] using h (i+1) (by simpa only [Nat.testBit_succ] using hi)
  · rintro ⟨h0, hs⟩ i hi
    cases i with
    | zero => simp [Nat.testBit_zero] at hi ⊢; omega
    | succ i => simpa only [Nat.testBit_succ] using hs i (by simpa only [Nat.testBit_succ] using hi)

theorem coefIncl (n a : Nat) : coef n a % 2 = 1 ↔ Incl a n := by
  by_cases hz : n = 0
  · subst n
    rw [inclCero]
    cases a <;> simp [coef]
  · let u := n/2
    let v := a/2
    have hu : u < n := by dsimp [u]; omega
    have ih := coefIncl u v
    rw [inclMitad]
    change _ ↔ (_ → _) ∧ Incl v u
    have he : n = 2*u+n%2 := (Nat.div_add_mod n 2).symm
    have ha : a = 2*v+a%2 := (Nat.div_add_mod a 2).symm
    by_cases hn : n%2=0 <;> by_cases hv : a%2=0
    · simp only [hn,hv, false_implies, true_and, Nat.zero_ne_one]
      rwa [show n=2*u by omega,show a=2*v by omega,(duplicacion u v).1]
    · have ha1 : a%2=1 := by omega
      simp only [hn,ha1, Nat.zero_ne_one, true_implies, false_and, iff_false]
      rw [show n=2*u by omega,show a=2*v+1 by omega,(duplicacion u v).2]; decide
    · have hn1 : n%2=1 := by omega
      simp [hn1,hv]
      rwa [show n=2*u+1 by omega,show a=2*v by omega,(fila_impar u v).1]
    · have hn1 : n%2=1 := by omega
      have ha1 : a%2=1 := by omega
      simp [hn1,ha1]
      rwa [show n=2*u+1 by omega,show a=2*v+1 by omega,(fila_impar u v).2]
termination_by n

/-- Las letras s,u,h del DAG son estrictamente positivas. -/
def Comparaciones (A Q : Nat) := ∃ s u h : Nat,
    0<s ∧ 0<u ∧ 0<h ∧ A+s=2*h*Q ∧ s+u=Q+1

theorem cocienteImpar (A Q : Nat) (hq : 0<Q) :
    Comparaciones A Q ↔ (A/Q)%2 = 1 := by
  constructor
  · rintro ⟨s,u,h,hs,hu,hh,he,huq⟩
    have h1 : s ≤ Q := by omega
    have hr : Q-s<Q := by omega
    have hmul : (2*h-1)*Q + Q = 2*h*Q := by
      calc
        _ = (2*h-1+1)*Q := by simp [Nat.add_mul]
        _ = _ := congrArg (· * Q) (by omega)
    have rep : A = (Q-s) + (2*h-1)*Q := by omega
    rw [rep, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hr]
    omega
  · intro hpar
    let r := A%Q
    let b := A/Q
    have hr : r < Q := Nat.mod_lt _ hq
    have hb : 2*(b/2+1) = b+1 := by dsimp [b]; omega
    have recup : Q*b+r=A := Nat.div_add_mod A Q
    refine ⟨Q-r,r+1,b/2+1,Nat.sub_pos_of_lt hr,Nat.succ_pos _,Nat.succ_pos _,?_,by omega⟩
    rw [hb, Nat.add_mul, Nat.mul_comm b Q]
    omega

theorem inclusionReal (n a : Nat) (hn : 0<n) :
    Comparaciones ((2^n+1)^n) ((2^n)^a) ↔ Incl a n := by
  rw [cocienteImpar _ _ (Nat.pow_pos (Nat.two_pow_pos _)), cocienteExacto n a hn, separacion]
  have par : 2^n % 2 = 0 := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  simpa [Nat.add_mod, Nat.mul_mod, par] using coefIncl n a

#print axioms inclusionReal

theorem inclSinAcarreo (a b : Nat) : Incl a (a+b) ↔ disjuntos a b :=
  (coefIncl (a+b) a).symm.trans (paridad a b)

theorem bitSumaDisjunta (a b i : Nat) (h : disjuntos a b) :
    (a+b).testBit i = (a.testBit i || b.testBit i) := by
  induction i generalizing a b with
  | zero =>
    have bajo := (dividir_bits a b).mp h |>.1
    by_cases x : a%2=1 <;> by_cases y : b%2=1 <;>
      simp [Nat.testBit_zero,x,y] <;> omega
  | succ i ih =>
    obtain ⟨bajo,alto⟩ := (dividir_bits a b).mp h
    have mitad : (a+b)/2 = a/2+b/2 := by omega
    simp only [Nat.testBit_succ,mitad,ih _ _ alto]

theorem mascaraExacta (Y H T : Nat) (sub : Incl T H) :
    Y &&& H = T ↔ ∃ a, Y = T + a ∧ Incl a (a+H) := by
  constructor
  · intro dato
    let a := Y ^^^ T
    have bt (i : Nat) : T.testBit i = (Y.testBit i && H.testBit i) := by
      rw [←dato,Nat.testBit_and]
    have disAH : disjuntos a H := by
      intro i
      dsimp [a]
      rw [Nat.testBit_xor,bt]
      cases Y.testBit i <;> cases H.testBit i <;> decide
    have disTA : disjuntos T a := by
      intro i
      dsimp [a]
      rw [Nat.testBit_xor,bt]
      cases Y.testBit i <;> cases H.testBit i <;> decide
    refine ⟨a,?_,(inclSinAcarreo _ _).mpr disAH⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bitSumaDisjunta _ _ _ disTA]
    dsimp [a]; rw [Nat.testBit_xor,bt]
    cases Y.testBit i <;> cases H.testBit i <;> decide
  · rintro ⟨a,rfl,ia⟩
    have disAH := (inclSinAcarreo _ _).mp ia
    have disTA : disjuntos T a := by
      intro i
      rcases disAH i with h|h
      · exact Or.inr h
      · cases x : T.testBit i with
        | false => exact Or.inl rfl
        | true => have hi := sub i x; simp [h] at hi
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,bitSumaDisjunta _ _ _ disTA]
    have s := sub i
    have d := disAH i
    cases t : T.testBit i <;> cases x : a.testBit i <;> cases b : H.testBit i <;> simp_all

theorem pruebaDeCampo (Y H T : Nat) (hh : 0<H) (sub : Incl T H) :
    Y &&& H = T ↔ T ≤ Y ∧
      Comparaciones ((2^(Y-T+H)+1)^(Y-T+H)) ((2^(Y-T+H))^(Y-T)) := by
  rw [inclusionReal _ _ (by omega),mascaraExacta Y H T sub]
  constructor
  · rintro ⟨a,rfl,h⟩
    simpa using h
  · rintro ⟨h,z⟩
    exact ⟨Y-T,by omega,z⟩

#print axioms pruebaDeCampo
end H2.A2
