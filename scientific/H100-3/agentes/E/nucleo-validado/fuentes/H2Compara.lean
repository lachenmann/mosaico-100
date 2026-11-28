import H2Algebra

namespace H2.Cert
open H100.Circuito

inductive Patron where
  | hoja
  | usa (k : Nat)
  | bin (a b : Patron)

structure Fila where
  iz : Nat
  de : Nat
  pi : Patron
  pd : Patron

def despliega (g : Nat → Nodo) (prev : Nat → Nat) (fin : Nat) (i : Nat) :
    Patron → Option Term
  | .usa k => if k < fin ∧ prev k = i then some (.atom (.corte k)) else none
  | .hoja => match g i with
    | .var s => some (.atom (.nombre s))
    | .cte n => some (.num n)
    | _ => none
  | .bin l r => do
    match g i with
    | .suma a b => return .add (← despliega g prev fin a l) (← despliega g prev fin b r)
    | .resta a b => return .sub (← despliega g prev fin a l) (← despliega g prev fin b r)
    | .prod a b => return .mul (← despliega g prev fin a l) (← despliega g prev fin b r)
    | _ => none

def valores (σ : String → Int) (base : Nat → Int) : Atomo → Int
  | .corte k => base k
  | .nombre s => σ s

theorem despliega_ok {g : Nat → Nodo} (hg : ∀ i, (g i).orden i = true)
    (σ : String → Int) (prev : Nat → Nat) (fin : Nat) (base : Nat → Int)
    (hbase : ∀ j < fin, base j = valor g σ (prev j)) (p : Patron) (i : Nat)
    (t : Term) (h : despliega g prev fin i p = some t) :
    et (valores σ base) t = valor g σ i := by
  induction p generalizing i t with
  | usa k =>
    simp only [despliega] at h; split at h
    · rename_i hc; cases h
      exact hc.2 ▸ hbase k hc.1
    · cases h
  | hoja =>
    rw [valor_ec _ _ _ (hg i)]
    cases hn : g i <;> simp [despliega, hn] at h <;> cases h <;> rfl
  | bin l r il ir =>
    rw [valor_ec _ _ _ (hg i)]
    cases hn : g i <;> simp only [despliega, hn, Option.bind_eq_bind] at h
    all_goals first | cases h | skip
    all_goals
      rename_i a b
      cases hl : despliega g prev fin a l <;> simp [hl] at h
      cases hr : despliega g prev fin b r <;> simp [hr] at h
      cases h
      simp only [et, Nodo.eval, il _ _ hl, ir _ _ hr]

def verifica (s g : Nat → Nodo) (filas : Nat → Fila) (n : Nat) : Bool :=
  let f := filas n
  match despliega s (fun k => (filas k).iz) n f.iz f.pi,
        despliega g (fun k => (filas k).de) n f.de f.pd with
  | some a, some b => coincide a b
  | _, _ => false

theorem verifica_ok {s g : Nat → Nodo} (hs : ∀ i, (s i).orden i = true)
    (hg : ∀ i, (g i).orden i = true) (filas : Nat → Fila) (n : Nat)
    (h : ∀ k < n, verifica s g filas k = true) (σ : String → Int) (k : Nat) (hk : k < n) :
    valor s σ (filas k).iz = valor g σ (filas k).de := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    let base j := valor s σ (filas j).iz
    have hc := h k hk
    cases hl : despliega s (fun j => (filas j).iz) k (filas k).iz (filas k).pi <;>
      simp only [verifica, hl, Bool.false_eq_true] at hc
    cases hr : despliega g (fun j => (filas j).de) k (filas k).de (filas k).pd <;>
      simp only [hr, Bool.false_eq_true] at hc
    exact (despliega_ok hs σ _ _ base (fun _ _ => rfl) _ _ _ hl).symm.trans
      ((coincide_ok (valores σ base) hc).trans
        (despliega_ok hg σ _ _ base (fun j hj => ih j hj (by omega)) _ _ _ hr))

#print axioms verifica_ok
end H2.Cert
