import Ensayo20
namespace E20.Par
open E19.Barrido E19.Contadores E19.Carga Etapa15
set_option maxHeartbeats 2000000
variable {T R : Type} [DecidableEq R] (P : Programa T (Reg (Aux R)))


def alguna (v i p : Nat) := ∃ n, ensayo P n v i p
def pasoLibre (v i p b q a d t u : Nat) := ∃ n, ok P n .next v i p b q a d t u

theorem inicioLibre (v : Nat) :
    num (lectorPar P) v ↔ alguna P v 1 1 := by
  unfold num alguna
  rw [sinCuenta]
  exact exists_congr (fun n => inicial P n v)

theorem pruebaLibre (v i p : Nat) :
    alguna P v i p ↔
      if v=q i*p^2 then aceptaDos P i p else pasoLibre P v i p (B i) (q i) 0 0 0 0 := by
  have h : alguna P v i p ↔ ∃ n, ensayo P (n+1) v i p := by
    constructor
    · rintro ⟨n,h⟩
      cases n with
      | zero => exact False.elim (sinPrueba P v i p h)
      | succ n => exact ⟨n,h⟩
    · rintro ⟨n,h⟩
      exact ⟨_,h⟩
  rw [h]
  by_cases he : v=q i*p^2
  · simp only [prueba,ite_eq_left he]
    exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨0,h⟩⟩
  · simp only [prueba,ite_eq_right he]
    exact Iff.rfl

theorem reiniciaLibre (v i : Nat) :
    pasoLibre P v i 1 (B i) (q i) 0 0 0 0 ↔ alguna P v 1 (i+1) :=
  exists_congr (fun n => reinicia P n v i)

theorem avanzaLibre (v i p : Nat) :
    pasoLibre P v i (p+2) (B i) (q i) 0 0 0 0 ↔ alguna P v (i+1) (p+1) :=
  exists_congr (fun n => avanza P n v i p)

theorem testigo (n v i p : Nat) (hi : 0<i) (hp : 0<p)
    (h : ensayo P n v i p) : Recibe (aceptaDos P) v := by
  induction n generalizing i p with
  | zero => exact False.elim (sinPrueba P v i p h)
  | succ n ih =>
    rw [prueba] at h
    by_cases he : v=q i*p^2
    · rw [ite_eq_left he] at h
      exact ⟨i,p,hi,hp,h,he⟩
    · rw [ite_eq_right he] at h
      match p with
      | 1 => exact ih 1 (i+1) (by decide) (by omega) ((reinicia P n _ _).mp h)
      | j+2 => exact ih (i+1) (j+1) (by omega) (by omega) ((avanza P n _ _ _).mp h)

def listo (a c i p : Nat) :=
  let v := q a*c^2
  (num (lectorPar P) v ↔ aceptaDos P a c) ∨
  (num (lectorPar P) v ↔ alguna P v i p)

theorem enlace {a c i p : Nat} (hc : 0<c) (hp : 0<p)
    (h : listo P a c i p) {j r : Nat}
    (e : pasoLibre P (q a*c^2) i p (B i) (q i) 0 0 0 0 ↔ alguna P (q a*c^2) j r) :
    listo P a c j r := by
  unfold listo at h ⊢
  dsimp only at h ⊢
  rcases h with h|h
  · exact .inl h
  rw [pruebaLibre] at h
  by_cases he : q a*c^2=q i*p^2
  · obtain ⟨rfl,rfl⟩ := unico hc hp he
    rw [ite_eq_left rfl] at h
    exact .inl h
  · rw [ite_eq_right he] at h
    exact .inr (h.trans e)

theorem diagonal {a c : Nat} (hc : 0<c) (n i p : Nat) (h : i+p=n) :
    listo P a c (i+1) (p+1) := by
  induction n generalizing i p with
  | zero =>
    have hi : i=0 := by omega
    have hp : p=0 := by omega
    subst i; subst p
    exact .inr (inicioLibre P _)
  | succ n ih =>
    induction i generalizing p with
    | zero =>
      have hp : p=n+1 := by omega
      subst p
      exact enlace P hc (by decide : 0<1) (ih n 0 rfl) (reiniciaLibre P _ _)
    | succ i ii =>
      exact enlace P hc (by omega : 0<p+2) (ii (p+1) (by omega)) (avanzaLibre P _ _ _)

theorem decodifica {i p : Nat} (hi : 0<i) (hp : 0<p) :
    num (lectorPar P) (q i*p^2) ↔ aceptaDos P i p := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rcases diagonal P (a:=a+1) hp (a+c) a c rfl with h|h
  · exact h
  · exact h.trans (by rw [pruebaLibre,ite_eq_left rfl])

theorem exacta (v : Nat) :
    num (lectorPar P) v ↔ Recibe (aceptaDos P) v := by
  constructor
  · intro h
    obtain ⟨n,e⟩ := (inicioLibre P v).mp h
    exact testigo P n v 1 1 (by decide) (by decide) e
  · rintro ⟨i,p,hi,hp,h,rfl⟩
    exact (decodifica P hi hp).mpr h

open E18.Puente E18.Cinta E19.Puente E16.Transporte H11.Fuente

theorem cinta {i p : Nat} (hi : 0<i) (hp : 0<p) {ps : List Bool}
    (e : numero ps=q i*p^2) :
    (∃ k, Admite (motor (lectorPar P)) ps k) ↔ aceptaDos P i p := by
  rw [lector,e,decodifica P hi hp]

theorem plano (ida : Ida) (vuelta : Vuelta) {i p : Nat} (hi : 0<i) (hp : 0<p)
    (u : Nat) : Logra (lectorPar P) i p u ↔ aceptaDos P i p :=
  (exacto _ ida vuelta hi hp u).symm.trans (decodifica P hi hp)

theorem resta (ida : Ida) (vuelta : Vuelta) :
    (∀ i p, 0<i → 0<p → (Emite i p ↔ aceptaDos P i p)) ↔
    (∀ i p, 0<i → 0<p → ∀ u, Emite i p ↔ Logra (lectorPar P) i p u) := by
  constructor
  · intro h i p hi hp u
    exact (h i p hi hp).trans (plano P ida vuelta hi hp u).symm
  · intro h i p hi hp
    exact (h i p hi hp 0).trans (plano P ida vuelta hi hp 0)

theorem rondas :
    Ejecuta (motor (lectorPar P)) ↔
    ∀ i p, 0<i → 0<p → (Emite i p ↔ aceptaDos P i p) := by
  rw [E19.Carga.enlace]
  constructor
  · intro h i p hi hp
    have he := h (q i*p^2) (Nat.mul_pos (qpos i) (Nat.pow_pos hp))
    rw [decodifica P hi hp, E16.Lector.reconoce] at he
    rw [he]
    constructor
    · intro e
      exact ⟨i,p,hi,hp,e,rfl⟩
    · rintro ⟨j,r,_,hr,ev,eq⟩
      obtain ⟨rfl,rfl⟩ := unico hp hr eq
      exact ev
  · intro h v _
    rw [exacta,E16.Lector.reconoce]
    constructor
    · rintro ⟨i,p,hi,hp,e,eq⟩
      exact ⟨i,p,hi,hp,(h i p hi hp).mpr e,eq⟩
    · rintro ⟨i,p,hi,hp,e,eq⟩
      exact ⟨i,p,hi,hp,(h i p hi hp).mp e,eq⟩

#print axioms rondas
#print axioms testigo
#print axioms exacta
#print axioms diagonal
#print axioms decodifica
#print axioms cinta
#print axioms plano
#print axioms resta
end E20.Par

