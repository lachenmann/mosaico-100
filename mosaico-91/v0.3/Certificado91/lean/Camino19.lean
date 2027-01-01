import Cinta18
namespace E19.Camino
open E18.Cinta
variable {S Γ : Type} {M : Motor S Γ}
variable {xs ys zs : List (C S Γ)} {i : Bool}

theorem unico (h : Paso M i xs ys) (g : Paso M i xs zs) : ys=zs := by
  induction h generalizing zs with
  | copia p ih =>
    cases g with
    | copia q => rw [ih q]
    | izq a =>
      generalize he : (_::_) = ls at p
      cases p <;> grind
  | fija a =>
    generalize he : (_::_) = ls at g
    cases g <;> grind
  | der a =>
    generalize he : (_::_) = ls at g
    cases g <;> grind
  | izq a =>
    generalize he : (_::_) = ls at g
    cases g with
    | copia p => cases p <;> grind
    | fija b | der b | izq b => grind

inductive Tiempo (M : Motor S Γ) : Nat → List (C S Γ) → Prop
  | fin {x xs} : Acepta M x → Tiempo M 0 (x::xs)
  | paso {xs ys n} : Paso M true xs ys → Tiempo M n ys → Tiempo M (n+1) xs

theorem reloj (h : Corre M xs) : ∃ n, Tiempo M n xs := by
  induction h with
  | fin h => exact ⟨_,.fin h⟩
  | paso p _ ih => obtain ⟨n,h⟩ := ih; exact ⟨_,.paso p h⟩

theorem amplía {n} (h : Tiempo M n xs) (gs : List Γ) :
    Tiempo M n (xs ++ cola gs) := by
  induction h with
  | fin h => exact .fin h
  | paso p _ ih => exact .paso (alargaPaso p gs) ih

def Activa (M : Motor S Γ) : List (C S Γ) → Prop
  | [] => False
  | x::_ => ¬ Acepta M x

/-- Tramo no vacío que solo admite la posible aceptación en su destino. -/
inductive Via (M : Motor S Γ) : List (C S Γ) → List (C S Γ) → Prop
  | uno {xs ys : List (C S Γ)} : Activa M xs → Paso M true xs ys → Via M xs ys
  | junta {xs ys zs : List (C S Γ)} : Via M xs ys → Via M ys zs → Via M xs zs

theorem Via.trae (h : Via M xs ys) (a : Corre M ys) : Corre M xs := by
  induction h with
  | uno _ p => exact .paso p a
  | junta _ _ ih ig => exact ih (ig a)

theorem Via.gasta (h : Via M xs ys) {n} (a : Tiempo M n xs) :
    ∃ k, k<n ∧ Tiempo M k ys := by
  induction h generalizing n with
  | uno h p =>
    cases a with
    | fin e => exact False.elim (h e)
    | @paso _ zs k q t => rw [unico p q]; exact ⟨k,by omega,t⟩
  | junta _ _ ih ig =>
    obtain ⟨k,hk,t⟩ := ih a
    obtain ⟨j,hj,u⟩ := ig t
    exact ⟨j, by omega, u⟩

theorem marca (ls : List Γ) (h : Paso M ls.isEmpty xs ys) :
    Paso M true (cola ls ++ xs) (cola ls ++ ys) := by
  suffices ∀ i : Bool, Paso M (i && ls.isEmpty) xs ys →
       Paso M i (cola ls ++ xs) (cola ls ++ ys) from this true h
  clear h
  induction ls with
  | nil => simp [cola]
  | cons g ls ih =>
    intro i a
    exact Paso.copia (ih false (by simpa using a))

#print axioms unico
#print axioms Via.gasta
end E19.Camino
