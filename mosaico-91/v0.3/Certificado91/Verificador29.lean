import Edicion29
/- Verificación de un testigo y búsqueda de una derivación a partir de su código.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace E29
open E27.Resultado E27.Formal H21.Enunciado M92.AM FJ10.Cinta
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

/-- Un resultado de sumar o multiplicar, con el signo de operación y el blanco de comparación. -/
def paso (v : Nat → Nat) (r : FilaA) : Bool × Nat × Nat :=
  (r.suma, if r.suma then v r.a + v r.b else v r.a * v r.b, v r.c)

def recorrido (v : Nat → Nat) :=
  edicion.map (fun z => paso v z.fila)

def verifica (v : Nat → Nat) : Bool :=
  (recorrido v).all fun z => z.2.1 == z.2.2

theorem paso_correcto (v : Nat → Nat) (r : FilaA) :
    ((paso v r).2.1 == (paso v r).2.2) = true ↔ E28.ecuacion v r := by
  cases h : r.suma <;> simp [paso,E28.ecuacion,h]

theorem recorrido_correcto (v : Nat → Nat) :
    verifica v = true ↔ ∀ t ∈ edicion, E28.ecuacion v t.fila := by
  unfold verifica recorrido
  rw [List.all_eq_true]
  constructor
  · exact fun h t ht => (paso_correcto v t.fila).mp
      (h _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
  · intro h z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact (paso_correcto v t.fila).mpr (h t ht)

theorem presupuesto (v : Nat → Nat) :
    (recorrido v).length = 91 ∧
    ((recorrido v).filter (fun z => z.1)).length = 38 ∧
    ((recorrido v).filter (fun z => !z.1)).length = 53 := by
  exact ⟨rfl,rfl,rfl⟩

theorem certificado (e p : Nat) : admite e p ↔
    ∃ y : Fin 104 → Positivo, verifica (valorN mosaico e p y) = true := by
  unfold admite
  exact exists_congr fun y => (recorrido_correcto _).symm

/-- El generador g devuelve, cuando emite, un código de conclusión y una derivación.
    No se supone una cota para el primer índice que produce una conclusión. -/
def busca (g : Nat → Option (Nat × Nat)) (p : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => match g n with
    | some (c,d) => if c=p then some d else busca g p n
    | none => busca g p n

theorem busca_correcta (g : Nat → Option (Nat × Nat)) (p n d : Nat)
    (h : busca g p n = some d) :
    ∃ t, t<n ∧ g t = some (p,d) := by
  induction n with
  | zero => simp [busca] at h
  | succ n ih =>
    cases e : g n with
    | none =>
      simp [busca,e] at h
      obtain ⟨t,ht,hg⟩ := ih h
      exact ⟨t,by omega,hg⟩
    | some z =>
      obtain ⟨c,u⟩ := z
      by_cases k : c=p
      · subst c
        simp [busca,e] at h
        subst u
        exact ⟨n,by omega,e⟩
      · simp [busca,e,k] at h
        obtain ⟨t,ht,hg⟩ := ih h
        exact ⟨t,by omega,hg⟩

theorem busca_completa (g : Nat → Option (Nat × Nat)) (p n d : Nat)
    (h : g n = some (p,d)) : busca g p (n+1) = some d := by
  simp [busca,h]

/-- Instancia para una máquina que enumera los códigos de teoremas.
    El vínculo entre una presentación formal y esa máquina es una premisa explícita. -/
theorem paraTeoria {n : Nat} (M : Maquina n) (D : Nat → Nat → Prop)
    (hM : ∀ p, 0<p → (enumera M p ↔ ∃ d, D p d)) :
    ∃ e : Nat, 0<e ∧ ∀ p, 0<p →
      ((∃ d, D p d) ↔ ∃ y : Fin 104 → Positivo, verifica (valorN mosaico e p y) = true) := by
  obtain ⟨e,he,h⟩ := porSecciones (fun p => ∃ d, D p d)
    ⟨n,M,fun p hp => (hM p hp).symm⟩
  exact ⟨e,he,fun p hp => (h p hp).trans (certificado e p)⟩

/-- Si, además, se dispone de un generador de derivaciones correcto y completo,
    cada testigo aceptado garantiza éxito de una búsqueda con algún presupuesto. -/
theorem recuperacion {n : Nat} (M : Maquina n) (D : Nat → Nat → Prop)
    (hM : ∀ p, 0<p → (enumera M p ↔ ∃ d, D p d))
    (g : Nat → Option (Nat × Nat))
    (hg : ∀ p d, D p d ↔ ∃ t, g t = some (p,d)) :
    ∃ e : Nat, 0<e ∧ ∀ p, 0<p →
      ((∃ y : Fin 104 → Positivo, verifica (valorN mosaico e p y) = true) ↔
        ∃ k d, busca g p k = some d ∧ D p d) := by
  obtain ⟨e,he,h⟩ := paraTeoria M D hM
  refine ⟨e,he,fun p hp => ?_⟩
  rw [←h p hp]
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨t,ht⟩ := (hg p d).mp hd
    exact ⟨t+1,d,busca_completa g p t d ht,hd⟩
  · rintro ⟨_,d,_,hd⟩
    exact ⟨d,hd⟩

#print axioms paso_correcto
#print axioms recorrido_correcto
#print axioms presupuesto
#print axioms certificado
#print axioms busca_correcta
#print axioms busca_completa
#print axioms paraTeoria
#print axioms recuperacion
end E29
