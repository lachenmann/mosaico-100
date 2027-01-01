import Barrido19
namespace E19.Contadores
open E19.Barrido E18.Cinta

inductive Op (S R : Type) where
  | inc (r : R) (t : S)
  | dec (r : R) (z p : S)
  | lee (z : S) (t : Bool → S)

structure Programa (S R : Type) where
  inicio : S
  fin : S
  codigo : S → Op S R

inductive Celda (R : Type) where
  | marca (r : R)
  | dato (b : Bool)
  | hueco
  deriving DecidableEq

variable {S R : Type} [DecidableEq R] (P : Programa S R)

abbrev Mem (R : Type) := List Bool × (R → Nat)
def agrega (r : R) (f : R → Nat) := fun i => if i=r then f i + 1 else f i
def quita (r : R) (f : R → Nat) := fun i => if i=r then f i - 1 else f i

def manda (x : Celda R) (w : Mem R) : Mem R :=
  match x with
  | .hueco => w
  | .dato b => (b::w.1,w.2)
  | .marca r => (w.1,agrega r w.2)

def interpreta : List (Celda R) → Mem R
  | [] => ([],fun _ => 0)
  | x::xs => manda x (interpreta xs)

def evalua (op : Op S R) (w : Mem R) : S × Mem R :=
  match op with
  | .inc r t => (t,w.1,agrega r w.2)
  | .dec r z p => if w.2 r=0 then (z,w) else (p,w.1,quita r w.2)
  | .lee z t => match w.1 with
    | [] => (z,w)
    | b::bs => (t b,bs,w.2)

def paso (s : S) := evalua (P.codigo s)

def actua (op : Op S R) (x : Celda R) : Option (S × Celda R) :=
  match op,x with
  | .dec r _ p,.marca j => if j=r then some (p,.hueco) else none
  | .lee _ t,.dato b => some (t b,.hueco)
  | _,_ => none

def alFinal : Op S R → S × Celda R
  | .inc r t => (t,.marca r)
  | .dec _ z _ | .lee z _ => (z,.hueco)

def plan : Plan S (Celda R) where
  inicio := P.inicio
  fin := P.fin
  dato := .dato
  acto s x := actua (P.codigo s) x
  fondo s := alFinal (P.codigo s)

theorem omite (op : Op S R) (x : Celda R) (w : Mem R) (h : actua op x = none) :
    evalua op (manda x w) = ((evalua op w).1,manda x (evalua op w).2) := by
  obtain ⟨bs,f⟩ := w
  cases op with
  | inc i t =>
    cases x with
    | marca j =>
      simp [manda,evalua]
      funext k
      simp [agrega]
      split <;> split <;> simp_all
    | _ => rfl
  | dec i z p =>
    cases x with
    | hueco => rfl
    | dato b =>
      by_cases hz : f i=0 <;> simp [manda,evalua,hz]
    | marca j =>
      have he : i≠j := by intro e;subst j;simp [actua] at h
      have ha : agrega j f i=f i := by simp [agrega,he]
      by_cases h0 : f i=0
      · simp [evalua,manda,ha,h0]
      simp [evalua,manda,ha,h0]
      funext k
      simp [agrega,quita]
      split <;> split <;> simp_all
  | lee z t =>
    cases x with
    | hueco => rfl
    | dato b => simp [actua] at h
    | marca j => cases bs <;> rfl

theorem ejecuta (op : Op S R) (x y : Celda R) (t : S) (w : Mem R)
    (h : actua op x = some (t,y)) :
    evalua op (manda x w) = (t,manda y w) := by
  obtain ⟨bs,f⟩ := w
  cases op with
  | inc => simp [actua] at h
  | lee =>
    cases x <;> simp [actua] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | dec i z p =>
    cases x with
    | marca j =>
      by_cases he : j=i
      · subst j
        simp [actua] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [manda,evalua,agrega]
        funext k
        by_cases hk : k=i <;> simp [quita,agrega,hk]
      · simp [actua,he] at h
    | _ => simp [actua] at h

theorem simula (s : S) (xs : List (Celda R)) :
    ((avanza (plan P) s xs).1,interpreta (avanza (plan P) s xs).2)
      = paso P s (interpreta xs) := by
  unfold paso
  induction xs with
  | nil =>
    simp only [avanza,plan,interpreta]
    cases P.codigo s <;> rfl
  | cons x xs ih =>
    rw [interpreta,avanza]
    cases h : (plan P).acto s x with
    | none =>
      rw [omite (P.codigo s) x (interpreta xs) h,←ih]
      rfl
    | some a =>
      obtain ⟨t,y⟩ := a
      rw [ejecuta (P.codigo s) x y t (interpreta xs) h]
      rfl

def inicial (ps : List Bool) : Mem R := (ps++[true],fun _ => 0)
def acepta (ps : List Bool) := Para P.fin (paso P) P.inicio (inicial ps)

theorem entrada_ok (ps : List Bool) : interpreta (entrada (plan P) ps) = inicial ps := by
  induction ps with
  | nil => rfl
  | cons b ps ih => exact congrArg (manda (Celda.dato b)) ih

theorem va {s xs} (h : Para P.fin (avanza (plan P)) s xs) :
    Para P.fin (paso P) s (interpreta xs) := by
  induction h with
  | finito => exact .finito
  | @siguiente s xs _ ih =>
    apply Para.siguiente
    rw [← simula P]
    exact ih

theorem viene {s w} (h : Para P.fin (paso P) s w) :
    ∀ xs, interpreta xs=w → Para P.fin (avanza (plan P)) s xs := by
  induction h with
  | finito => exact fun _ _ => .finito
  | @siguiente s w _ ih =>
    rintro xs rfl
    apply Para.siguiente
    rw [← simula P] at ih
    exact ih _ rfl

theorem correcto (ps : List Bool) :
    (∃ k, Admite (cinta (plan P)) ps k) ↔ acepta P ps := by
  rw [compila]
  constructor
  · intro h
    have hh := va P h
    rw [entrada_ok] at hh
    exact hh
  · intro h
    exact viene P h _ (entrada_ok P ps)

#print axioms correcto
#print axioms simula
end E19.Contadores
