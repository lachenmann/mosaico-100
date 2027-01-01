import Camino19
namespace E19.Barrido
open E18.Cinta E19.Camino

structure Plan (S Γ : Type) where
  inicio : S
  fin : S
  dato : Bool → Γ
  acto : S → Γ → Option (S × Γ)
  fondo : S → S × Γ

inductive Fase (S : Type) where
  | busca (s : S) | vuelve (s : S)
  deriving DecidableEq

variable {S Γ : Type} (P : Plan S Γ)

def cinta : Motor (Fase S) (Option Γ) where
  inicio := .busca P.inicio
  acepta := .busca P.fin
  dato b := some (P.dato b)
  blanco := none
  instr
  | i,.vuelve s,g => if i then some (.busca s,g,.fija) else some (.vuelve s,g,.izq)
  | _,.busca s,none => some (.vuelve (P.fondo s).1,some (P.fondo s).2,.fija)
  | _,.busca s,some x =>
    match P.acto s x with
    | some (t,y) => some (.vuelve t,some y,.fija)
    | none => some (.busca s,some x,.der)

def avanza (s : S) : List Γ → S × List Γ
  | [] => ((P.fondo s).1,[(P.fondo s).2])
  | x::xs =>
    match P.acto s x with
    | some (t,y) => (t,y::xs)
    | none => let z := avanza s xs; (z.1,x::z.2)

def pone (s : Fase S) : List (Option Γ) → List (C (Fase S) (Option Γ))
  | [] => []
  | x::xs => .cabeza s x :: cola xs

def pad (xs : List Γ) (k : Nat) := xs.map some ++ List.replicate k none
def base (s : S) (xs : List Γ) (k : Nat) := pone (.busca s) (pad xs k)

theorem regresa (s : S) (ls : List (Option Γ)) (y : Option Γ) (rs : List (Option Γ)) :
    Via (cinta P) (cola ls ++ .cabeza (.vuelve s) y :: cola rs)
      (pone (.busca s) (ls ++ y::rs)) := by
  obtain ⟨rl,rfl⟩ : ∃ rl, ls=List.reverse rl := ⟨ls.reverse, by simp⟩
  induction rl generalizing y rs with
  | nil =>
    exact .uno (by simp [Activa,Acepta,cola,cinta]) (.fija rfl)
  | cons x rl ih =>
    rw [List.reverse_cons]
    generalize rl.reverse = ls at ih ⊢
    have h := marca (M:=cinta P) ls (Paso.izq (M:=cinta P) (s:=Fase.vuelve s)
      (t:=Fase.vuelve s) (g:=y) (h:=y) (gs:=rs) (f:=x) rfl)
    simp only [cola,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
    exact Via.junta (.uno (by cases ls <;> simp [Activa,Acepta]) h) (ih x (y::rs))

theorem busca (s : S) (hs : s ≠ P.fin) (ls : List (Option Γ)) (xs : List Γ) (k : Nat) :
    ∃ j ≥ k, Via (cinta P) (cola ls ++ base s xs (k+1))
       (pone (.busca (avanza P s xs).1) (ls ++ pad (avanza P s xs).2 j)) := by
  induction xs generalizing ls with
  | nil =>
    refine ⟨k, Nat.le_refl _, ?_⟩
    simp only [base,pad,List.map_nil,List.nil_append,List.replicate_succ,pone,avanza,List.map_singleton,List.singleton_append]
    exact Via.junta (.uno (by cases ls <;> simp [cola,Activa,Acepta,cinta,hs])
      (marca ls (Paso.fija (M:=cinta P) (t:=.vuelve (P.fondo s).1) (h:=some (P.fondo s).2) rfl)))
      (regresa P _ ls _ _)
  | cons x xs ih =>
    cases e : P.acto s x with
    | some a =>
      obtain ⟨t,y⟩ := a
      refine ⟨k+1,by omega,?_⟩
      simp only [base,pad,List.map_cons,List.cons_append,pone,avanza,e]
      exact Via.junta (.uno (by cases ls <;> simp [cola,Activa,Acepta,cinta,hs])
        (marca ls (Paso.fija (M:=cinta P) (t:=.vuelve t) (h:=some y) (by simp [cinta,e]))))
        (regresa P _ ls _ _)
    | none =>
      obtain ⟨j,hj,h⟩ := ih (ls++[some x])
      refine ⟨j,hj,?_⟩
      simp only [avanza,e,pad,List.map_cons,List.cons_append] at h ⊢
      rw [List.append_assoc, List.singleton_append] at h
      have he : ∃ z zs, pad xs (k+1) = z::zs := by
        cases xs <;> simp [pad,List.replicate_succ]
      obtain ⟨z,zs,hz⟩ := he
      have ed : pad (x::xs) (k+1) = some x::z::zs := by rw [←hz];rfl
      rw [base,hz] at h
      simp only [cola,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,pone] at h
      rw [base,ed,pone]
      exact Via.junta (.uno (by cases ls <;> simp [cola,Activa,Acepta,cinta,hs])
         (marca ls (Paso.der (M:=cinta P) (t:=.busca s) (h:=some x) (by simp [cinta,e])))) h

theorem instruccion (s : S) (hs : s ≠ P.fin) (xs : List Γ) (k : Nat) :
    ∃ j ≥ k, Via (cinta P) (base s xs (k+1))
       (base (avanza P s xs).1 (avanza P s xs).2 j) :=
  busca P s hs [] xs k

inductive Para {S W : Type} (fin : S) (f : S → W → S × W) : S → W → Prop
  | finito {w} : Para fin f fin w
  | siguiente {s w} : Para fin f (f s w).1 (f s w).2 → Para fin f s w

variable {P} {s : S} {xs : List Γ} {k n : Nat}

theorem termina (xs : List Γ) {k : Nat} (hk : 0 < k) :
    Corre (cinta P) (base P.fin xs k) := by
  cases k with
  | zero => omega
  | succ k =>
    cases xs with
    | nil =>
      simp only [base,pad,List.map_nil,List.nil_append,List.replicate_succ,pone]
      exact .fin rfl
    | cons x xs => exact .fin rfl

theorem ida (h : Para P.fin (avanza P) s xs) :
    ∃ b : Nat, ∀ j ≥ b, Corre (cinta P) (base s xs j) := by
  induction h with
  | finito => exact ⟨1,fun _ h => termina _ h⟩
  | @siguiente s xs _ ih =>
    by_cases hs : s=P.fin
    · subst s; exact ⟨1,fun _ h => termina _ h⟩
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+1,?_⟩
    rintro (_|j) hj
    · omega
    obtain ⟨l,hl,via⟩ := instruccion P s hs xs j
    exact via.trae (hb _ (by omega))

theorem vuelta (h : Tiempo (cinta P) n (base s xs k)) (hk : n < k) :
    Para P.fin (avanza P) s xs := by
  induction n using Nat.strongRecOn generalizing k s xs with
  | ind n ih =>
    by_cases hs : s=P.fin
    · subst s; exact .finito
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨l,hl,via⟩ := instruccion P s hs xs k
      obtain ⟨j,hj,t⟩ := via.gasta h
      exact .siguiente (ih _ hj t (by omega))

def entrada (P : Plan S Γ) (ps : List Bool) := ps.map P.dato ++ [P.dato true]

theorem inicial (P : Plan S Γ) (ps : List Bool) (k : Nat) :
    inicia (cinta P) (datos (cinta P) ps k) =
      base P.inicio (entrada P ps) (k+1) := by
  cases ps <;> simp [inicia,datos,cinta,base,pone,pad,entrada,cola,Function.comp_def]

theorem compila (P : Plan S Γ) (ps : List Bool) :
    (∃ k, Admite (cinta P) ps k) ↔ Para P.fin (avanza P) P.inicio (entrada P ps) := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨n,t⟩ := reloj h
    have hh := amplía t (List.replicate n none)
    have e : inicia (cinta P) (datos (cinta P) ps k) ++ cola (S:=Fase S) (List.replicate n none) =
        base P.inicio (entrada P ps) (k+1+n) := by
      rw [inicial]
      cases ps <;> simp [base,entrada,pad,pone,cola]
    rw [e] at hh
    exact vuelta hh (by omega)
  · intro h
    obtain ⟨k,hk⟩ := ida h
    exact ⟨k,by rw [Admite,inicial]; exact hk _ (by omega)⟩

#print axioms compila
#print axioms regresa
#print axioms instruccion
end E19.Barrido
