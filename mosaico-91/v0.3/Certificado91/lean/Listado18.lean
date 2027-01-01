import Cinta18
/-! Enumeración efectiva de las fichas para estados y alfabeto finitos. -/
namespace E18.Listado
open E18.Cinta E17.Fichas

variable {S Γ : Type} (M : Motor S Γ)

def estados (ss : List S) : List (K S) :=
  .lee :: .borde :: .relleno :: .antes :: .hecho ::
  (ss.map K.derecha ++ ss.map K.izquierda)

def letras (ss : List S) (gs : List Γ) : List (C S Γ) :=
  gs.map C.libre ++ ss.flatMap fun s => gs.map (C.cabeza s)

variable [DecidableEq S] [DecidableEq Γ]

def tp (i : Bool) : K S → C S Γ → K S → C S Γ → Bool
  | .antes,.libre g,.antes,.libre h => decide (g=h)
  | .hecho,.libre g,.hecho,.libre h => decide (g=h)
  | .antes,.cabeza s g,.hecho,.cabeza t h => decide (M.instr i s g=some (t,h,.fija))
  | .antes,.cabeza s g,.derecha t,.libre h => decide (M.instr i s g=some (t,h,.der))
  | .derecha t,.libre g,.hecho,.cabeza u h => decide (t=u ∧ g=h)
  | .antes,.libre g,.izquierda t,.cabeza u h => decide (t=u ∧ g=h)
  | .izquierda t,.cabeza s g,.hecho,.libre h => decide (M.instr i s g=some (t,h,.izq))
  | _,_,_,_ => false

def tb : K S → Bool → K S → Γ → Bool
  | .lee,b,.lee,g => decide (g=M.dato b)
  | .lee,true,.borde,g => decide (g=M.dato true)
  | .borde,false,.relleno,g => decide (g=M.blanco)
  | .relleno,false,.relleno,g => decide (g=M.blanco)
  | _,_,_,_ => false

theorem tp_iff {q r : K S} {i : Bool} {x y : C S Γ} :
    tp M i q x r y=true ↔ P M i q x r y := by
  constructor
  · intro h
    unfold tp at h
    split at h <;> try simp only [decide_eq_true_eq] at h
    · subst_vars; exact .antes
    · subst_vars; exact .hecho
    · exact .fija h
    · exact .der h
    · obtain ⟨rfl,rfl⟩ := h; exact .recibe
    · obtain ⟨rfl,rfl⟩ := h; exact .adivina
    · exact .izq h
    · contradiction
  · intro h
    cases h <;> simp_all [tp]

omit [DecidableEq S] in
theorem tb_iff {q r : K S} {b : Bool} {g : Γ} :
    tb M q b r g=true ↔ B M q b r g := by
  constructor
  · intro h
    unfold tb at h
    split at h <;> try simp only [decide_eq_true_eq] at h
    · subst_vars; exact .dato
    · subst_vars; exact .ultimo
    · subst_vars; exact .blanco
    · subst_vars; exact .otro
    · contradiction
  · intro h
    cases h <;> simp [tb]

def fin : Fase → K S → Bool
  | .copia,q => decide (q=.relleno)
  | .paso,q => decide (q=.hecho)

def finBor : H (K S) → Bool
  | .cero | .borra => true
  | _ => false

omit [DecidableEq Γ] in
theorem hf {p : Fase} {q : K S} :
    fin p q=true ↔ (tabla M).final p q := by cases p <;> simp [fin,tabla]

omit [DecidableEq S] in
theorem hb {h : H (K S)} : finBor h=true ↔ (h=.cero ∨ h=.borra) := by
  cases h <;> simp [finBor]

def prueba : H (K S) → V (C S Γ) → H (K S) → V (C S Γ) → Bool
  | .cero,.cero,.cero,.cero => true
  | .cero,.cero,.cero,.semilla _ => true
  | .cero,.semilla b,.lee .copia q,.marca (.cabeza s g) =>
      decide (s=M.inicio) && tb M .lee b q g
  | .lee p r,.marca x,.lee .paso q,.marca y => fin p r && tp M true .antes x q y
  | .lee .copia q,.semilla b,.lee .copia r,.letra (.libre g) => tb M q b r g
  | .lee .paso q,.letra x,.lee .paso r,.letra y => tp M false q x r y
  | .lee p r,.marca (.cabeza s _),h,.cero => fin p r && decide (s=M.acepta) && finBor h
  | .borra,.letra _,h,.cero => finBor h
  | _,_,_,_ => false

theorem prueba_iff {o e : H (K S)} {n s : V (C S Γ)} :
    prueba M o n e s=true ↔ Regla (tabla M) o n e s := by
  constructor
  · intro h
    unfold prueba at h
    split at h
    · exact .vacia
    · exact .origen _
    · rw [Bool.and_eq_true,decide_eq_true_eq,tb_iff] at h
      obtain ⟨rfl,h⟩ := h
      exact .copia ⟨_,h,rfl⟩
    · rw [Bool.and_eq_true,hf M,tp_iff] at h
      exact .paso h.1 h.2
    · exact .sigue (.copia ⟨_,(tb_iff M).mp h,rfl⟩)
    · exact .sigue (.paso ((tp_iff M).mp h))
    · rw [Bool.and_eq_true,Bool.and_eq_true,hf M,decide_eq_true_eq,hb] at h
      exact .borraIni h.1.1 h.1.2 h.2
    · exact .borraSig (hb.mp h)
    · contradiction
  · intro h
    cases h with
    | vacia => rfl
    | origen => rfl
    | copia a =>
      obtain ⟨g,t,rfl⟩ := a
      simp [prueba,tb_iff,t]
    | paso h a => simp only [prueba,Bool.and_eq_true,hf M,tp_iff]; exact ⟨h,a⟩
    | sigue h =>
      cases h with
      | copia a =>
        obtain ⟨g,t,rfl⟩ := a
        exact (tb_iff M).mpr t
      | paso a => exact (tp_iff M).mpr a
    | @borraIni p r x h f a z =>
      cases x with
      | libre => exact False.elim a
      | cabeza s g =>
        change s=M.acepta at a
        simp [prueba,hf M,f,a,hb,z]
    | borraSig a => exact hb.mpr a

def listado (ss : List S) (gs : List Γ) :=
  (candidatos (letras ss gs) (estados ss)).filter fun (o,n,e,s) => prueba M o n e s

theorem fiel {ss : List S} {gs : List Γ}
    (totalS : ∀ s, s∈ss) (totalG : ∀ g, g∈gs)
    (o e : H (K S)) (n s : V (C S Γ)) :
    (o,n,e,s) ∈ listado M ss gs ↔ Regla (tabla M) o n e s := by
  have hK (k : K S) : k ∈ estados ss := by cases k <;> simp [estados,totalS]
  have hC (c : C S Γ) : c ∈ letras ss gs := by cases c <;> simp [letras,totalS,totalG]
  have hH (x : H (K S)) : x ∈ horizontales (estados ss) := by
    cases x with
    | lee p q => cases p <;> simp [horizontales,hK]
    | _ => simp [horizontales]
  have hV (x : V (C S Γ)) : x ∈ verticales (letras ss gs) := by
    cases x with
    | semilla b => cases b <;> simp [verticales]
    | _ => simp [verticales,hC]
  have h : (o,n,e,s) ∈ candidatos (letras ss gs) (estados ss) :=
    List.mem_flatMap.mpr ⟨o,hH o,List.mem_flatMap.mpr ⟨n,hV n,
      List.mem_flatMap.mpr ⟨e,hH e,List.mem_map.mpr ⟨s,hV s,rfl⟩⟩⟩⟩
  simp only [listado,List.mem_filter,h,true_and,prueba_iff]

#print axioms prueba_iff
#print axioms fiel
end E18.Listado
