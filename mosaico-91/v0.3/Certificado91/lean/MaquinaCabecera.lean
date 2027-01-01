import MaquinaTransporte

namespace H12.Maquina
open H100.Interprete H11.Fuente

/-- Una pasada comienza con la ROM conservada y con dos copias independientes del contador. -/
def primera (p n : Nat) (tail : List Bool) : Registros :=
  {r1:=p, r6:=cinta tail,r9:=n,r10:=cinta tail,r11:=1,r13:=n}

theorem cabecera (e p n : Nat) (tail : List Bool) (he : 0<e)
    (h : campo (carga e)=some (n,tail)) (hn : 0<n) :
    R 0 (inicial e p) 37 (primera p n tail) := by
  apply (entradaCampo e p he).trans
  apply (campoValido {r1:=p,r7:=1} (carga e) 0 n tail h).trans
  avanzaP fila132 con 0
  apply (mover20 {r1:=p,r6:=cinta tail} n 0).trans
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  avanzaP fila22 con k
  avanzaI fila23
  apply (mover24 {r1:=p,r9:=k+1} (cinta tail) 0).trans
  avanzaI fila26
  apply (copia27 {r1:=p,r9:=k+1,r11:=1} (cinta tail) 0 0).trans
  simpa [primera] using copia32 {r1:=p,r6:=cinta tail,r10:=cinta tail,r11:=1} (k+1) 0 0

theorem cabeceraTruncada (e p : Nat) (he : 0<e) (h : campo (carga e)=none) :
    ∃ s, R 0 (inicial e p) 212 s := by
  exact ⟨_,(entradaCampo e p he).trans (campoInvalido {r1:=p,r7:=1} (carga e) 0 h)⟩

theorem cabeceraVacia (e p : Nat) (tail : List Bool) (he : 0<e)
    (h : campo (carga e)=some (0,tail)) :
    ∃ s, R 0 (inicial e p) 212 s := by
  refine ⟨{r1:=p,r6:=cinta tail},(entradaCampo e p he).trans ?_⟩
  apply (campoValido {r1:=p,r7:=1} (carga e) 0 0 tail h).trans
  avanzaP fila132 con 0
  avanzaZ fila20
  avanzaZ fila22
  exact .id _

theorem terminalUnico {s t u : Estado} (ht : Llega s t) (hu : Llega s u)
    (tt : ∀ v, ¬Paso t v) (tu : ∀ v, ¬Paso u v) : t=u := by
  induction ht with
  | id =>
    cases hu with
    | id => rfl
    | mas p _ => exact False.elim (tt _ p)
  | mas p _ ih =>
    cases hu with
    | id => exact False.elim (tu _ p)
    | mas q tail => cases pasoDeterminista p q; exact ih tail tt

theorem cabeceraInvalidaSilenciosa (e p : Nat) (he : 0<e)
    (inv : campo (carga e)=none ∨ ∃ tail, campo (carga e)=some (0,tail)) :
    (¬Emite e p) ∧ (∀ b, ¬ Llega ⟨0,banco (inicial e p)⟩ ⟨211,b⟩) := by
  constructor
  · apply invalidoSilencioso
    rcases inv with h | ⟨tail,h⟩
    · simp [carga] at h; simp [decodifica,guard,he,h]
    · simp [carga] at h; simp [decodifica,guard,he,h]
  · have reject : ∃ s, R 0 (inicial e p) 212 s := by
      rcases inv with h | ⟨tail,h⟩
      · exact cabeceraTruncada _ _ he h
      · exact cabeceraVacia _ _ tail he h
    obtain ⟨s,hs⟩ := reject
    intro b acc
    have h := terminalUnico hs acc (rechazaTerminal _) (aceptaTerminal _)
    have := congrArg Estado.pc h
    exact (by decide : (212:Nat) ≠ 211) this

#print axioms cabecera
#print axioms cabeceraInvalidaSilenciosa
end H12.Maquina
