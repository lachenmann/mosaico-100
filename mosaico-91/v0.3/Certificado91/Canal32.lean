import Std
/- SPDX-License-Identifier: GPL-3.0-only
   A. Peña. MOSAICO-91. Restricciones de un único dato de entrada.
   El receptor Q es arbitrario. No se imponen requisitos de decidibilidad. -/
namespace E32.Canal
def Cortes (R : Nat → Nat → Prop) : Prop :=
  ∀ k : Nat, 0 < k → ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0 < p → (R e p ↔ p ≤ k)
def Extremos (R : Nat → Nat → Prop) : Prop :=
  (∃ a : Nat, 0 < a ∧ ∀ p : Nat, 0 < p → R a p) ∧
  (∃ b : Nat, 0 < b ∧ ∀ p : Nat, 0 < p → ¬R b p)

/-- Un conjunto con a lo sumo un elemento por clase de residuos está acotado.
    La inducción solo añade una clase cada vez. -/
theorem acotado (S : Nat → Prop) (b : Nat)
    (h : ∀ x y, S x → S y → x % b = y % b → x ≤ y) (n : Nat) :
    ∃ t, ∀ x, S x → x % b < n → x ≤ t := by
  induction n with
  | zero => exact ⟨0, fun _ _ hm => by omega⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    by_cases hy : ∃ y, S y ∧ y % b = n
    · obtain ⟨y,sy,my⟩ := hy
      refine ⟨t+y, fun x sx mx => ?_⟩
      by_cases hm : x % b = n
      · exact Nat.le_trans (h x y sx sy (hm.trans my.symm)) (by omega)
      · exact Nat.le_trans (ht x sx (by omega)) (by omega)
    · exact ⟨t, fun x sx mx => ht x sx (by
        have hn : x % b ≠ n := fun he => hy ⟨x,sx,he⟩
        omega)⟩

def Ultimo (Q : Nat → Prop) (b x : Nat) : Prop :=
  Q x ∧ ∀ r : Nat, 0 < r → ¬ Q (x + b*r)

theorem unico (Q : Nat → Prop) (b x y : Nat)
    (hx : Ultimo Q b x) (hy : Ultimo Q b y) (hm : x%b = y%b) : x ≤ y := by
  by_cases hc : x/b ≤ y/b
  · have h := Nat.mul_le_mul_left b hc
    have h1 := Nat.mod_add_div x b
    have h2 := Nat.mod_add_div y b
    omega
  · have hxy : y + b*(x/b - y/b) = x := by
      rw [Nat.mul_sub]
      have h1 := Nat.mod_add_div x b
      have h2 := Nat.mod_add_div y b
      have h3 := Nat.mul_le_mul_left b (show y/b ≤ x/b by omega)
      omega
    exact False.elim (hy.2 _ (by omega : 0 < x/b - y/b) (hxy.symm ▸ hx.1))

/-- Ningún dato afín con coeficientes naturales sirve para todos los segmentos
    iniciales finitos positivos, aun con receptor arbitrario. -/
theorem afin (a b c : Nat) (Q : Nat → Prop) :
    ¬ Cortes (fun e p => Q (a*e + b*p + c)) := by
  intro h
  by_cases hb : b = 0
  · obtain ⟨e,_,he⟩ := h 1 (by decide)
    simp only [hb,Nat.zero_mul,Nat.add_zero] at he
    exact (by decide : ¬(2:Nat) ≤ 1) ((he 2 (by decide)).mp ((he 1 (by decide)).mpr (by decide)))
  have bp : 0 < b := by omega
  obtain ⟨t,ht⟩ := acotado (Ultimo Q b) b (unico Q b) b
  obtain ⟨e,_,he⟩ := h (t+1) (by omega)
  have hx : Ultimo Q b (a*e + b*(t+1) + c) := by
    refine ⟨(he (t+1) (by omega)).mpr (by omega), fun r hr hq => ?_⟩
    have eq : a*e + b*(t+1+r) + c = a*e + b*(t+1) + c + b*r := by
      rw [Nat.mul_add b (t+1) r]
      omega
    rw [← eq] at hq
    have := (he (t+1+r) (by omega)).mp hq
    omega
  have := ht _ hx (Nat.mod_lt _ bp)
  have := Nat.le_mul_of_pos_left (t+1) bp
  omega

theorem simetrico (d : Nat → Nat → Nat) (Q : Nat → Prop)
    (hs : ∀ e p, d e p = d p e) : ¬ Extremos (fun e p => Q (d e p)) := by
  rintro ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
  apply hb' a ha
  rw [hs]
  exact ha' b hb

inductive Hoja where
  | indice
  | entrada
  | literal (v : Nat)
def valor (e p : Nat) : Hoja → Nat
  | .indice => e
  | .entrada => p
  | .literal v => v
inductive Dato where
  | hoja (x : Hoja)
  | suma (x y : Hoja)
  | producto (x y : Hoja)
def dato (e p : Nat) : Dato → Nat
  | .hoja x => valor e p x
  | .suma x y => valor e p x + valor e p y
  | .producto x y => valor e p x * valor e p y

theorem una (d : Dato) (Q : Nat → Prop) :
    ¬ (Cortes (fun e p => Q (dato e p d)) ∧ Extremos (fun e p => Q (dato e p d))) := by
  rintro ⟨hc, he⟩
  have hi (f : Nat → Nat) : ¬ Cortes (fun e _ => Q (f e)) := by
    intro h
    obtain ⟨e,_,h⟩ := h 1 (by decide)
    exact (by decide : ¬(2:Nat) ≤ 1) ((h 2 (by decide)).mp ((h 1 (by decide)).mpr (by decide)))
  have hp (f : Nat → Nat) : ¬ Extremos (fun _ p => Q (f p)) := by
    rintro ⟨⟨_,_,h⟩,⟨_,_,g⟩⟩
    exact g 1 (by decide) (h 1 (by decide))
  cases d <;> (first | (rename_i x y; cases x <;> cases y) | (rename_i x; cases x))
  all_goals simp only [dato,valor] at hc he
  all_goals first | exact hi _ hc | exact hp _ he | exact simetrico _ Q (by intros; first | apply Nat.add_comm | apply Nat.mul_comm) he
end E32.Canal
#print axioms E32.Canal.acotado
#print axioms E32.Canal.unico
#print axioms E32.Canal.afin
#print axioms E32.Canal.simetrico
#print axioms E32.Canal.una
