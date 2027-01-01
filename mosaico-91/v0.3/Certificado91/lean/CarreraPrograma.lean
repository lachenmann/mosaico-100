import Fuente

namespace H12.CarreraPrograma
open H11.Fuente

def Destinos (n : Nat) : Instruccion → Prop
  | .halt => True
  | .inc _ j | .out _ j => j<n
  | .dec _ z s => z<n ∧ s<n

theorem instruccionValida (n : Nat) (xs ys : List Bool) (i : Instruccion)
    (h : instruccion n xs=some (i,ys)) : Destinos n i := by
  cases ho : campo xs with
  | none => simp [instruccion,ho] at h
  | some op =>
    obtain ⟨o,ts⟩ := op
    match o with
    | 0 => simp [instruccion,ho] at h; obtain ⟨rfl,_⟩ := h; trivial
    | 1 =>
      cases hr : campo ts with
      | none => simp [instruccion,ho,hr] at h
      | some pair =>
        obtain ⟨r,us⟩ := pair
        cases hu : campo us with
        | none => simp [instruccion,ho,hr,hu] at h
        | some dest =>
          obtain ⟨u,vs⟩ := dest
          by_cases rango : u<n
          · simp [instruccion,ho,hr,hu,rango,guard] at h
            obtain ⟨rfl,_⟩ := h
            exact rango
          · simp [instruccion,ho,hr,hu,rango,guard] at h; cases h
    | 2 =>
      cases hr : campo ts with
      | none => simp [instruccion,ho,hr] at h
      | some pair =>
        obtain ⟨r,us⟩ := pair
        cases hu : campo us with
        | none => simp [instruccion,ho,hr,hu] at h
        | some dest =>
          obtain ⟨u,vs⟩ := dest
          by_cases rango : u<n
          · cases hv : campo vs with
            | none => simp [instruccion,ho,hr,hu,rango,hv,guard] at h
            | some second =>
              obtain ⟨v,ws⟩ := second
              by_cases lim : v<n
              · simp [instruccion,ho,hr,hu,hv,rango,lim,guard] at h
                obtain ⟨rfl,_⟩ := h
                exact ⟨rango,lim⟩
              · simp [instruccion,ho,hr,hu,hv,rango,lim,guard] at h; cases h
          · simp [instruccion,ho,hr,hu,rango,guard] at h; cases h
    | 3 =>
      cases hr : campo ts with
      | none => simp [instruccion,ho,hr] at h
      | some pair =>
        obtain ⟨r,us⟩ := pair
        cases hu : campo us with
        | none => simp [instruccion,ho,hr,hu] at h
        | some dest =>
          obtain ⟨u,vs⟩ := dest
          by_cases rango : u<n
          · simp [instruccion,ho,hr,hu,rango,guard] at h
            obtain ⟨rfl,_⟩ := h
            exact rango
          · simp [instruccion,ho,hr,hu,rango,guard] at h; cases h
    | k+4 => simp [instruccion,ho] at h

theorem listaValida (n k : Nat) (xs : List Bool) (pg : List Instruccion)
    (h : lista n k xs=some pg) : pg.length=k ∧ ∀ i∈pg, Destinos n i := by
  induction k generalizing xs pg with
  | zero =>
    cases xs with
    | nil => simp [lista] at h; subst pg; simp
    | cons => simp [lista] at h
  | succ k ih =>
    cases hx : instruccion n xs with
    | none => simp [lista,hx] at h
    | some a =>
      obtain ⟨i,ys⟩ := a
      cases tail : lista n k ys with
      | none => simp [lista,hx,tail] at h
      | some is =>
        simp [lista,hx,tail] at h
        subst pg
        obtain ⟨length,rest⟩ := ih ys is tail
        exact ⟨by simp [length],fun j hj => (List.mem_cons.mp hj).elim
          (fun eq => eq ▸ instruccionValida n xs ys i hx) (rest j)⟩

theorem consulta {n k j : Nat} {xs : List Bool} {pg : List Instruccion}
    (h : lista n k xs=some pg) (hj : j<k) :
    ∃ i, pg[j]?=some i ∧ Destinos n i := by
  obtain ⟨len,valid⟩ := listaValida _ _ _ _ h
  have bound : j<pg.length := len ▸ hj
  exact ⟨pg[j], List.getElem?_eq_getElem bound, valid _ (List.getElem_mem bound)⟩

#print axioms listaValida
end H12.CarreraPrograma
