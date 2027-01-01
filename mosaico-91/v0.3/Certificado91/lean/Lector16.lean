import Fuente
import Pareja15

/-!
El ensayo de índice i y tiempo k es un programa total. La diagonal s limita
ambos, sin oráculo de pertenencia. Se usa la semántica original de Fuente.
-/
namespace E16.Lector
open H11.Fuente Etapa15

def instante (pg : List Instruccion) : Nat → Option Config
  | 0 => some inicial
  | k+1 => do
    let s ← instante pg k
    let (t,_) ← paso pg s
    return t

theorem trayectoria {pg : List Instruccion} {s : Config} :
    Alcanza pg s ↔ ∃ k, instante pg k = some s := by
  constructor
  · intro h
    induction h with
    | inicio => exact ⟨0,rfl⟩
    | sigue _ hs ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k+1,by simp [instante,hk,hs]⟩
  · rintro ⟨k,hk⟩
    induction k generalizing s with
    | zero =>
      simp [instante] at hk
      rw [←hk]
      exact Alcanza.inicio
    | succ k ih =>
      cases he : instante pg k with
      | none => simp [instante,he] at hk
      | some a =>
        cases hs : paso pg a with
        | none => simp [instante,he,hs] at hk
        | some b =>
          obtain ⟨t,ev⟩ := b
          simp [instante,he,hs] at hk
          rw [←hk]
          exact Alcanza.sigue (ih he) hs

def salida (i k : Nat) : Option Nat := do
  let pg ← decodifica i
  let s ← instante pg k
  let (_,ev) ← paso pg s
  ev

theorem sale {i p : Nat} : (∃ k, salida i k = some p) ↔ Emite i p := by
  constructor
  · rintro ⟨k,h⟩
    cases hpg : decodifica i with
    | none => simp [salida,hpg] at h
    | some pg =>
      cases hs : instante pg k with
      | none => simp [salida,hpg,hs] at h
      | some s =>
        cases ht : paso pg s with
        | none => simp [salida,hpg,hs,ht] at h
        | some a =>
          obtain ⟨t,ev⟩ := a
          have hev : ev = some p := by simpa [salida,hpg,hs,ht] using h
          rw [hev] at ht
          exact ⟨pg,s,t,hpg,trayectoria.mpr ⟨k,hs⟩,ht⟩
  · rintro ⟨pg,s,t,hpg,hs,ht⟩
    obtain ⟨k,hk⟩ := trayectoria.mp hs
    exact ⟨k,by simp [salida,hpg,hk,ht]⟩

def prueba (v i k : Nat) : Bool :=
  match salida i k with
  | none => false
  | some p => decide (0<i ∧ v=q i*p^2)

def ronda (v s : Nat) : Bool :=
  (List.range (s+1)).any fun i =>
    (List.range (s+1)).any fun k => prueba v i k

theorem diagonal {v s : Nat} : ronda v s = true ↔
    ∃ i k, i≤s ∧ k≤s ∧ prueba v i k = true := by
  simp only [ronda,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨i,hi,k,hk,h⟩
    exact ⟨i,k,hi,hk,h⟩
  · rintro ⟨i,k,hi,hk,h⟩
    exact ⟨i,hi,k,hk,h⟩

theorem monotona {v s t : Nat} (le : s≤t) (h : ronda v s=true) : ronda v t=true := by
  obtain ⟨i,k,a,b,c⟩ := diagonal.mp h
  exact diagonal.mpr ⟨i,k,Nat.le_trans a le,Nat.le_trans b le,c⟩

theorem reconoce {v : Nat} : (∃ s, ronda v s=true) ↔ Recibe Emite v := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨i,k,_,_,h⟩ := diagonal.mp hs
    cases hp : salida i k with
    | none => simp [prueba,hp] at h
    | some p =>
      have em : Emite i p := sale.mp ⟨k,hp⟩
      simp only [prueba,hp,decide_eq_true_eq] at h
      exact ⟨i,p,h.1,emisionPositiva em,em,h.2⟩
  · rintro ⟨i,p,hi,_,em,eq⟩
    obtain ⟨k,hk⟩ := sale.mpr em
    exact ⟨i+k,diagonal.mpr ⟨i,k,by omega,by omega,by simp [prueba,hk,hi,eq]⟩⟩

theorem lector {i p : Nat} (hi : 0<i) (hp : 0<p) :
    (∃ v s, (2*q i)*(p*p)=2*v ∧ ronda v s=true) ↔ Emite i p := by
  rw [← dosProductos Emite hi hp]
  constructor
  · rintro ⟨v,s,hv,hs⟩
    exact ⟨p*p,2*q i*(p*p),v,Nat.mul_pos hp hp,
      Nat.mul_pos (Nat.mul_pos (by decide) (qpos i)) (Nat.mul_pos hp hp),
      rfl,rfl,hv,reconoce.mp ⟨s,hs⟩⟩
  · rintro ⟨z,d,v,_,_,rfl,rfl,hv,h⟩
    obtain ⟨s,hs⟩ := reconoce.mpr h
    exact ⟨v,s,hv,hs⟩

theorem ejemplo : ∃ v s, (2*q 29880)*(1*1)=2*v ∧ ronda v s=true :=
  (lector (by decide) (by decide)).mpr H11.Fuente.ejemplo

#print axioms trayectoria
#print axioms sale
#print axioms monotona
#print axioms reconoce
#print axioms lector
#print axioms ejemplo
end E16.Lector
