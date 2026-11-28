import Std

namespace H22.Teorias

abbrev Regla := List Nat × Nat

/-- Cada etapa finita publica axiomas e instancias de reglas concretas. -/
structure Presentacion where
  axiomas : Nat → List Nat
  reglas : Nat → List Regla

def Cerrado (t : Presentacion) (S : Nat → Prop) : Prop :=
  (∀ i a, a ∈ t.axiomas i → S a) ∧
  (∀ i r, r ∈ t.reglas i → (∀ a ∈ r.1, S a) → S r.2)

def Dem (t : Presentacion) (p : Nat) : Prop := ∀ S, Cerrado t S → S p

def niveles (t : Presentacion) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let vistos := niveles t n
    let dias := List.range (n+1)
    vistos ++ dias.flatMap t.axiomas ++
      ((dias.flatMap t.reglas).filter (fun r => r.1.all (fun a => decide (a ∈ vistos)))).map Prod.snd

theorem comprueba (t : Presentacion) (n a : Nat) :
    a ∈ niveles t (n+1) ↔ a ∈ niveles t n ∨
    (∃ i, i≤n ∧ a ∈ t.axiomas i) ∨
    ∃ i r, i≤n ∧ r ∈ t.reglas i ∧ (∀ b ∈ r.1, b ∈ niveles t n) ∧ r.2=a := by
  simp only [niveles,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,
    List.mem_filter,List.all_eq_true,decide_eq_true_eq,Nat.lt_succ_iff]
  grind

theorem crece {t : Presentacion} {i j a : Nat} (h : i≤j) (p : a ∈ niveles t i) :
    a ∈ niveles t j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    simpa [eq] using p
  | succ j ih =>
    by_cases eq : i=j+1
    · simpa [eq] using p
    · exact (comprueba ..).mpr (Or.inl (ih (by omega)))

private theorem comunes (t : Presentacion) (xs : List Nat)
    (h : ∀ a ∈ xs, ∃ n, a ∈ niveles t n) : ∃ n, ∀ a ∈ xs, a ∈ niveles t n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨i,hi⟩ := h a (by simp)
    obtain ⟨j,hj⟩ := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    refine ⟨max i j,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hx
    · exact crece (Nat.le_max_left ..) hi
    · exact crece (Nat.le_max_right ..) (hj _ hx)

theorem enumeracion (t : Presentacion) (p : Nat) :
    Dem t p ↔ ∃ n, p ∈ niveles t n := by
  constructor
  · intro h
    apply h
    constructor
    · intro i a ha
      exact ⟨i+1,(comprueba ..).mpr (.inr (.inl ⟨i,Nat.le_refl _,ha⟩))⟩
    · intro i r hr prem
      obtain ⟨j,hj⟩ := comunes t r.1 prem
      exact ⟨max i j+1,(comprueba ..).mpr (.inr (.inr ⟨i,r,Nat.le_max_left .., hr,
        fun a ha => crece (Nat.le_max_right ..) (hj a ha),rfl⟩))⟩
  · rintro ⟨n,h⟩ S ⟨ax,reg⟩
    induction n generalizing p with
    | zero => simp [niveles] at h
    | succ n ih =>
      rcases (comprueba ..).mp h with prev|⟨i,_,ha⟩|⟨i,r,_,hr,prem,rfl⟩
      · exact ih _ prev
      · exact ax _ _ ha
      · exact reg _ _ hr (fun b hb => ih _ (prem _ hb))

#print axioms enumeracion
end H22.Teorias
