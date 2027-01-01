import UnivCodigo

/- MOSAICO-92. Correspondencia entre los enumeradores por registros y el programa v1.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Univ
open H11.Fuente

private theorem campoDestino {n : Nat} {xs ys : List Bool} {i : Instruccion}
    (h : instruccion n xs = some (i, ys)) : Destinos n (recupera i) := by
  unfold instruccion at h
  cases h₀ : campo xs with
  | none => simp [h₀] at h
  | some u =>
    obtain ⟨op, tail⟩ := u
    cases h₁ : campo tail with
    | none =>
      match op with
      | 0 => simp [h₀] at h; rw [← h.1]; trivial
      | 1 | 2 | 3 | _+4 => simp [h₀, h₁] at h
    | some u =>
      obtain ⟨r, t⟩ := u
      match op with
      | 0 => simp [h₀] at h; rw [← h.1]; trivial
      | 1 | 2 | 3 =>
        cases h₂ : campo t with
        | none => simp [h₀,h₁,h₂] at h
        | some u =>
          obtain ⟨j, rest⟩ := u
          by_cases hj : j < n
          · cases h₃ : campo rest with
            | none =>
              simp [h₀,h₁,h₂,h₃,guard,failure,hj] at h
              all_goals rw [← h.1]; exact hj
            | some u =>
              obtain ⟨v,more⟩ := u
              by_cases hv : v < n
              · simp [h₀,h₁,h₂,h₃,guard,failure,hj,hv] at h
                rw [← h.1]
                simp [recupera, Destinos, hj, hv]
              · simp [h₀,h₁,h₂,h₃,guard,failure,hj,hv] at h
                all_goals rw [← h.1]; exact hj
          · simp [h₀,h₁,h₂,guard,failure,hj] at h
      | _+4 => simp [h₀] at h

private theorem guardaLista {n k : Nat} {xs : List Bool} {I : List Instruccion}
    (h : lista n k xs = some I) :
    I.length = k ∧ ∀ i ∈ I, Destinos n (recupera i) := by
  induction k generalizing xs I with
  | zero =>
      cases xs <;> simp [lista] at h
      subst I
      simp
  | succ k ih =>
      cases h₀ : instruccion n xs with
      | none => simp [lista, h₀] at h
      | some u =>
        obtain ⟨i, tail⟩ := u
        cases h₁ : lista n k tail with
        | none => simp [lista,h₀,h₁] at h
        | some J =>
          simp [lista,h₀,h₁] at h
          subst I
          have ht := ih h₁
          exact ⟨by simp [ht.1], fun j hj => by
            rcases List.mem_cons.mp hj with rfl|hmem
            · exact campoDestino h₀
            · exact ht.2 j hmem⟩

theorem admisibleDecodificado {e : Nat} {I : List Instruccion}
    (h : decodifica e = some I) : Admisible (I.map recupera) := by
  have he : 0 < e := by
    by_cases hc : 0 < e
    · exact hc
    · simp [decodifica,guard,failure,hc] at h
  cases h₀ : campo ((List.range (Nat.log2 e)).reverse.map e.testBit) with
  | none => simp [List.map_reverse] at h₀; simp [decodifica,guard,failure,he,h₀] at h
  | some u =>
      obtain ⟨n,tail⟩ := u
      simp [List.map_reverse] at h₀
      by_cases hn : 0 < n
      · simp [decodifica,guard,failure,he,h₀,hn] at h
        have hg := guardaLista h
        unfold Admisible
        rw [List.length_map, hg.1]
        exact ⟨hn, fun i hi => by
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
          exact hg.2 j hj⟩
      · simp [decodifica,guard,failure,he,h₀,hn] at h

theorem unPaso {P : Programa} {q f j g o}
    (h : Paso P q f j g o) : paso (P.map traduce) ⟨q,f⟩ = some (⟨j,g⟩,o) := by
  cases h with
  | inc h => simp [paso,h,traduce]; rfl
  | cero h hz => simp [paso,h,traduce,hz]
  | dec h hp => simp [paso,h,traduce,Nat.ne_of_gt hp]; rfl
  | mudo h hz => simp [paso,h,traduce,hz]
  | out h hp => simp [paso,h,traduce,Nat.ne_of_gt hp]

theorem deshacePaso {P : Programa} {s t : Config} {o}
    (h : paso (P.map traduce) s = some (t,o)) : Paso P s.pc s.r t.pc t.r o := by
  cases s with
  | mk q f =>
    cases hi : P[q]? with
    | none => simp [paso,hi] at h
    | some i =>
      cases i with
      | alto => simp [paso,hi,traduce] at h
      | inc r j =>
        simp [paso,hi,traduce] at h
        obtain ⟨rfl,rfl⟩ := h
        exact .inc hi
      | dec r z p =>
        by_cases hz : f r = 0
        · simp [paso,hi,traduce,hz] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .cero hi hz
        · simp [paso,hi,traduce,hz] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .dec hi (Nat.pos_of_ne_zero hz)
      | out r j =>
        by_cases hz : f r = 0
        · simp [paso,hi,traduce,hz] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .mudo hi hz
        · simp [paso,hi,traduce,hz] at h
          obtain ⟨rfl,rfl⟩ := h
          exact .out hi (Nat.pos_of_ne_zero hz)

theorem camino {P : Programa} {q f}
    (h : Llega P q f) : Alcanza (P.map traduce) ⟨q,f⟩ := by
  induction h with
  | inicio => exact .inicio
  | sigue _ st ih => exact .sigue ih (unPaso st)

theorem deshaceCamino {P : Programa} {s : Config}
    (h : Alcanza (P.map traduce) s) : Llega P s.pc s.r := by
  induction h with
  | inicio => exact .inicio
  | sigue _ st ih => exact .sigue ih (deshacePaso st)

theorem coincide {P : Programa} {e : Nat} (he : decodifica e = some (P.map traduce))
    (p : Nat) : Produce P p ↔ Emite e p := by
  constructor
  · rintro ⟨q,f,j,g,hu,hs⟩
    exact ⟨P.map traduce,⟨q,f⟩,⟨j,g⟩,he,camino hu,unPaso hs⟩
  · rintro ⟨I,s,t,hd,hu,hs⟩
    rw [he] at hd
    cases hd
    exact ⟨s.pc,s.r,t.pc,t.r,deshaceCamino hu,deshacePaso hs⟩

/-- Una numeración explícita. La traducción tiene el mismo código para todos
    los resultados p y preserva tanto la existencia como la ausencia de salidas. -/
theorem compila (P : Programa) (h : Admisible P) :
    0 < codigo P ∧ ∀ p : Nat, Produce P p ↔ Emite (codigo P) p :=
  ⟨(serializa P h).1, coincide (serializa P h).2⟩

/-- Los códigos mal formados se realizan por el programa de parada.
    El caso válido se recupera usando las guardas de instrucción y longitud. -/
theorem inversa (e : Nat) : ∃ P, Admisible P ∧ ∀ p : Nat, Produce P p ↔ Emite e p := by
  cases hd : decodifica e with
  | none =>
    refine ⟨[.alto], ?_, ?_⟩
    · simp [Admisible,Destinos]
    · intro p
      constructor
      · rintro ⟨q,f,j,g,_,hs⟩
        cases hs with
        | out hin _ =>
          cases q <;> simp at hin
      · exact fun h => False.elim (invalidoSilencioso e p hd h)
  | some I =>
    exact ⟨I.map recupera,admisibleDecodificado hd,
      coincide (by rw [traduce_recupera]; exact hd)⟩

theorem secciones (W : Nat → Prop) :
    CE W ↔ ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0 < p → (W p ↔ Emite e p) := by
  constructor
  · rintro ⟨P,hP,hW⟩
    obtain ⟨hp,hc⟩ := compila P hP
    exact ⟨codigo P,hp,fun p h => (hW p h).trans (hc p)⟩
  · rintro ⟨e,_,hW⟩
    obtain ⟨P,hP,hc⟩ := inversa e
    exact ⟨P,hP,fun p h => (hW p h).trans (hc p).symm⟩

#print axioms compila
#print axioms inversa
#print axioms secciones
end FJ10.Univ
