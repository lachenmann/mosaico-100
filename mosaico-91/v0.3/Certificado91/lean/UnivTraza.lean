import UnivMaquina

/- MOSAICO-92. Rutas finitas y recuperación de emisiones en simulaciones.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Univ

inductive Ruta (P : Programa) : Nat → Banco → Nat → Banco → List Nat → Prop where
  | nil (q f) : Ruta P q f q f []
  | cons {q f j g o k h l} (s : Paso P q f j g o) (u : Ruta P j g k h l) :
      Ruta P q f k h (o.toList ++ l)

theorem Ruta.trans {P : Programa} {q f j g k h l m}
    (a : Ruta P q f j g l) (b : Ruta P j g k h m) : Ruta P q f k h (l ++ m) := by
  induction a with
  | nil => exact b
  | cons s _ ih => rw [List.append_assoc]; exact Ruta.cons s (ih b)


theorem Paso.unico {P : Programa} {q f j g o k h v}
    (a : Paso P q f j g o) (b : Paso P q f k h v) : j = k ∧ g = h ∧ o = v := by
  cases a <;> cases b <;> grind

private inductive Espera (P : Programa) (p : Nat) : Nat → Nat → Banco → Prop where
  | ahora {q f j g} : Paso P q f j g (some p) → Espera P p 0 q f
  | luego {q f j g o k} : Paso P q f j g o → Espera P p k j g → Espera P p (k+1) q f

private theorem esperaInicio {P : Programa} {p : Nat} (a : Produce P p) :
    ∃ n, Espera P p n 0 (fun _ => 0) := by
  obtain ⟨q,f,j,g,r,s⟩ := a
  suffices aux : ∀ {k q f}, Llega P q f → Espera P p k q f →
      ∃ n, Espera P p n 0 (fun _ => 0) from aux r (.ahora s)
  intro k q f u
  induction u generalizing k with
  | inicio => exact fun h => ⟨k,h⟩
  | sigue _ a ih => exact fun h => ih (.luego a h)

private theorem consume {P : Programa} {q f j g l p k}
    (a : Ruta P q f j g l) (h : Espera P p k q f) :
    p ∈ l ∨ ∃ i, i ≤ k ∧ Espera P p i j g := by
  induction a generalizing k with
  | nil => exact Or.inr ⟨k,Nat.le_refl _,h⟩
  | cons s _ ih =>
      cases h with
      | ahora t =>
        have hv := (s.unico t).2.2
        simp [hv]
      | luego t u =>
        obtain ⟨rfl,rfl,_⟩ := s.unico t
        rcases ih u with hmem | ⟨i,hi,hw⟩
        · exact Or.inl (List.mem_append_right _ hmem)
        · exact Or.inr ⟨i,Nat.le_succ_of_le hi,hw⟩

theorem Ruta.avanza {P : Programa} {q f j g l}
    (a : Ruta P q f j g l) (b : Llega P q f) : Llega P j g := by
  induction a with
  | nil => exact b
  | cons s _ ih => exact ih (.sigue b s)

theorem Ruta.publica {P : Programa} {q f j g l p}
    (a : Ruta P q f j g l) (b : Llega P q f) (c : p ∈ l) : Produce P p := by
  induction a with
  | nil => cases c
  | @cons q f j g o k h l s _ ih =>
    rcases List.mem_append.mp c with hmem|hmem
    · cases o with
      | none => cases hmem
      | some v =>
        have hv : p = v := by simpa using hmem
        subst v
        exact ⟨q,f,j,g,b,s⟩
    · exact ih (.sigue b s) hmem

/-- El primer paso silencioso de cada bloque garantiza progreso real. Un
    evento de la ejecución aparece tras un número finito de pasos. Cada bloque
    sin él reduce estrictamente ese número, sin exigir una cota del bloque. -/
theorem simulacion {P : Programa} (q : Nat → Nat) (f : Nat → Banco) (o : Nat → List Nat)
    (h0 : q 0 = 0) (h1 : f 0 = (fun _ => 0))
    (h : ∀ n, ∃ j g, Paso P (q n) (f n) j g none ∧
      Ruta P j g (q (n+1)) (f (n+1)) (o n))
    (p : Nat) : Produce P p ↔ ∃ n, p ∈ o n := by
  constructor
  · intro a
    obtain ⟨k,w⟩ := esperaInicio a
    suffices aux : ∀ k n, Espera P p k (q n) (f n) → ∃ i, p ∈ o i from
      aux k 0 (by rw [h0,h1]; exact w)
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro n hw
      obtain ⟨j,g,s,r⟩ := h n
      cases hw with
      | ahora t => cases (s.unico t).2.2
      | luego t u =>
        obtain ⟨rfl,rfl,_⟩ := s.unico t
        rcases consume r u with hmem | ⟨i,hi,hw'⟩
        · exact ⟨n,hmem⟩
        · exact ih i (Nat.lt_succ_of_le hi) (n+1) hw'
  · rintro ⟨n,hmem⟩
    have llega : ∀ m, Llega P (q m) (f m) := by
      intro m
      induction m with
      | zero => rw [h0,h1]; exact .inicio
      | succ m ih =>
        obtain ⟨_,_,s,r⟩ := h m
        exact r.avanza (.sigue ih s)
    obtain ⟨_,_,s,r⟩ := h n
    exact r.publica (.sigue (llega n) s) hmem

#print axioms simulacion
end FJ10.Univ
