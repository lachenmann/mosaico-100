import Interprete
import Fuente

namespace H12.ComposicionPasos
open H100.Interprete
open H11

inductive Pasos : Nat → Estado → Estado → Prop where
  | cero (s) : Pasos 0 s s
  | mas {n a b c} : Paso a b → Pasos n b c → Pasos (n+1) a c

theorem conLongitud {a b : Estado} (h : Llega a b) : ∃ n, Pasos n a b := by
  induction h with
  | id => exact ⟨0,.cero _⟩
  | mas p _ ih => obtain ⟨n,q⟩ := ih; exact ⟨n+1,.mas p q⟩

theorem consume {a b : Estado} (seg : Llega a b) (m : Banco) {n : Nat}
    (camino : Pasos n a ⟨211,m⟩) : ∃ k, k≤n ∧ Pasos k b ⟨211,m⟩ := by
  induction seg generalizing n with
  | id => exact ⟨_,Nat.le_refl _,camino⟩
  | mas p _ ih =>
    cases camino with
    | cero => exact False.elim (aceptaTerminal _ _ p)
    | mas q ruta =>
      cases pasoDeterminista p q
      obtain ⟨k,le,resto⟩ := ih ruta
      exact ⟨k,by omega,resto⟩

def Tramo (a b : Estado) := ∃ c, Paso a c ∧ Llega c b

theorem consumeMenos {a b : Estado} (s : Tramo a b) (m : Banco) {n : Nat}
    (camino : Pasos n a ⟨211,m⟩) : ∃ k, k<n ∧ Pasos k b ⟨211,m⟩ := by
  obtain ⟨c,p,l⟩ := s
  cases camino with
  | cero => exact False.elim (aceptaTerminal _ _ p)
  | mas q ruta =>
    cases pasoDeterminista p q
    obtain ⟨k,le,r⟩ := consume l m ruta
    exact ⟨k,by omega,r⟩

theorem rechazoExcluye {a : Estado} {r b : Banco} (h : Llega a ⟨212,r⟩)
    {n : Nat} (v : Pasos n a ⟨211,b⟩) : False := by
  obtain ⟨k,_,resto⟩ := consume h b v
  cases resto with
  | mas p => exact rechazaTerminal _ _ p

inductive Hasta (pg : List Fuente.Instruccion) (p : Nat) : Fuente.Config → Prop where
  | emite {s t} : Fuente.paso pg s=some (t,some p) → Hasta pg p s
  | sigue {s t evt} : Fuente.paso pg s=some (t,evt) → Hasta pg p t → Hasta pg p s

theorem proximaEmision (e p : Nat) : Fuente.Emite e p ↔
    ∃ pg, Fuente.decodifica e=some pg ∧ Hasta pg p Fuente.inicial := by
  constructor
  · rintro ⟨pg,s,t,hd,alc,h⟩
    refine ⟨pg,hd,?_⟩
    have alInicio {s} (r : Fuente.Alcanza pg s) : Hasta pg p s → Hasta pg p Fuente.inicial := by
      induction r with
      | inicio => exact id
      | sigue _ step ih => exact fun z => ih (.sigue step z)
    exact alInicio alc (.emite h)
  · rintro ⟨pg,hd,h⟩
    have h' {s} (z : Hasta pg p s) (alc : Fuente.Alcanza pg s) : Fuente.Emite e p := by
      induction z with
      | emite paso => exact ⟨_,_,_,hd,alc,paso⟩
      | sigue paso _ ih => exact ih (.sigue alc paso)
    exact h' h .inicio

def Acepta (a : Estado) := ∃ b, Llega a ⟨211,b⟩
def Rechaza (a : Estado) := ∃ b, Llega a ⟨212,b⟩

/-- Contratos locales de una instrucción de la fuente, sin cuantificar sobre ejecuciones futuras. -/
def PasoMacro (pg : List Fuente.Instruccion) (p : Nat) (inv : Fuente.Config → Estado → Prop) :=
  ∀ s a, inv s a →
    match Fuente.paso pg s with
    | none => Rechaza a
    | some (t,evt) => if evt=some p then Acepta a else ∃ b, Tramo a b ∧ inv t b

theorem completo {pg p inv} (macroPaso : PasoMacro pg p inv) {s a}
    (rel : inv s a) (em : Hasta pg p s) : Acepta a := by
  induction em generalizing a with
  | emite paso =>
    have k := macroPaso _ _ rel
    simpa only [paso,ite_true] using k
  | @sigue s t evt paso _ ih =>
    have k := macroPaso _ _ rel
    by_cases hit : evt=some p
    · simpa only [paso,ite_eq_left hit] using k
    · simp only [paso,ite_eq_right hit] at k
      obtain ⟨b,⟨c,head,tail⟩,rel'⟩ := k
      obtain ⟨m,v⟩ := ih rel'
      exact ⟨m,.mas head (tail.trans v)⟩

theorem correcto {pg p inv} (macroPaso : PasoMacro pg p inv) {s a}
    (rel : inv s a) (acepta : Acepta a) : Hasta pg p s := by
  obtain ⟨m,camino⟩ := acepta
  obtain ⟨n,v⟩ := conLongitud camino
  clear camino
  induction n using Nat.strongRecOn generalizing s a with
  | ind n ih =>
    have k := macroPaso _ _ rel
    cases hx : Fuente.paso pg s with
    | none =>
      rw [hx] at k
      obtain ⟨b,rech⟩ := k
      exact False.elim (rechazoExcluye rech v)
    | some par =>
      obtain ⟨t,evt⟩ := par
      by_cases pos : evt=some p
      · exact .emite (pos ▸ hx)
      · simp only [hx,ite_eq_right pos] at k
        obtain ⟨b,tr,rel'⟩ := k
        obtain ⟨j,lt,v'⟩ := consumeMenos tr m v
        exact .sigue hx (ih j lt rel' v')

theorem transporteInicial {a b : Estado} (seg : Llega a b) : Acepta a ↔ Acepta b := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨n,r⟩ := conLongitud h
    obtain ⟨k,_,s⟩ := consume seg m r
    have olvida {i x y} (rt : Pasos i x y) : Llega x y := by
      induction rt with
      | cero => exact .id _
      | mas p _ ih => exact .mas p ih
    exact ⟨_,olvida s⟩
  · rintro ⟨m,l⟩; exact ⟨m,seg.trans l⟩

#print axioms correcto
#print axioms completo
#print axioms proximaEmision
end H12.ComposicionPasos
