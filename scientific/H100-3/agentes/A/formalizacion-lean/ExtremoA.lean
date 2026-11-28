import Fuente
import Teorias22

/- Extensión nueva H100-3/A. No afirma la corrección del compilador general. -/
namespace H103.A
open H11.Fuente H22.Teorias

/-- Un árbol deductivo finito: cada instancia tiene una lista finita de premisas. -/
inductive Prueba (t : Presentacion) : Nat → Prop where
  | axioma (dia p : Nat) (publicado : p ∈ t.axiomas dia) : Prueba t p
  | regla (dia : Nat) (r : Regla) (publicada : r ∈ t.reglas dia)
      (hijos : ∀ a ∈ r.1, Prueba t a) : Prueba t r.2

theorem prueba_iff_dem (t : Presentacion) (p : Nat) : Prueba t p ↔ Dem t p := by
  constructor
  · intro h S hS
    induction h with
    | axioma dia p hp => exact hS.1 dia p hp
    | regla dia r hr hijos ih => exact hS.2 dia r hr ih
  · intro h
    apply h
    exact ⟨fun i a ha => .axioma i a ha, fun i r hr hijos => .regla i r hr hijos⟩

/-- Iterador ejecutable de la semántica v1. El tiempo es número de transiciones. -/
def estado (pg : List Instruccion) : Nat → Option Config
  | 0 => some inicial
  | n+1 => do
      let s ← estado pg n
      let (u, _) ← paso pg s
      pure u

theorem estado_alcanza (pg : List Instruccion) (n : Nat) (s : Config)
    (h : estado pg n = some s) : Alcanza pg s := by
  induction n generalizing s with
  | zero => simp [estado] at h; subst s; exact .inicio
  | succ n ih =>
    cases he : estado pg n with
    | none => simp [estado, he] at h
    | some u =>
      cases hp : paso pg u with
      | none => simp [estado, he, hp] at h
      | some v =>
        obtain ⟨v, q⟩ := v
        simp [estado, he, hp] at h
        subst s
        exact .sigue (ih u he) hp

theorem alcanza_estado {pg : List Instruccion} {s : Config} (h : Alcanza pg s) :
    ∃ n, estado pg n = some s := by
  induction h with
  | inicio => exact ⟨0, rfl⟩
  | sigue _ hp ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, by simp [estado, hn, hp]⟩

/-- Observación ejecutable del evento en la transición n; ningún acceso al DAG. -/
def evento (pg : List Instruccion) (n : Nat) : Option Nat := do
  let s ← estado pg n
  let (_, q) ← paso pg s
  q

theorem evento_iff (pg : List Instruccion) (p : Nat) :
    (∃ n, evento pg n = some p) ↔
    ∃ s u, Alcanza pg s ∧ paso pg s = some (u, some p) := by
  constructor
  · rintro ⟨n, hn⟩
    cases hs : estado pg n with
    | none => simp [evento, hs] at hn
    | some s =>
      cases hp : paso pg s with
      | none => simp [evento, hs, hp] at hn
      | some v =>
        obtain ⟨u, q⟩ := v
        simp [evento, hs, hp] at hn
        exact ⟨s, u, estado_alcanza pg n s hs, by simpa [hn] using hp⟩
  · rintro ⟨s, u, hs, hp⟩
    obtain ⟨n, hn⟩ := alcanza_estado hs
    exact ⟨n, by simp [evento, hn, hp]⟩

theorem emite_iff_replay (e p : Nat) : Emite e p ↔
    ∃ pg n, decodifica e = some pg ∧ evento pg n = some p := by
  constructor
  · rintro ⟨pg, s, u, hd, hs, hp⟩
    obtain ⟨n, hn⟩ := (evento_iff pg p).mpr ⟨s, u, hs, hp⟩
    exact ⟨pg, n, hd, hn⟩
  · rintro ⟨pg, n, hd, hn⟩
    obtain ⟨s, u, hs, hp⟩ := (evento_iff pg p).mp ⟨n, hn⟩
    exact ⟨pg, s, u, hd, hs, hp⟩

#print axioms prueba_iff_dem
#print axioms estado_alcanza
#print axioms alcanza_estado
#print axioms emite_iff_replay
end H103.A
