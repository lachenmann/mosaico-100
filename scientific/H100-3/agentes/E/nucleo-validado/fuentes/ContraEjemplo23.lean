import Fuente
import Contra100

namespace H23.Contraejemplo
open H11.Fuente

private def programa : List Instruccion := [.inc 0 1,.out 0 2,.halt]
private def despues := actualiza inicial.r 0 1

theorem decodificaLiteral : decodifica 501196=some programa := by decide

private theorem estados {s : Config} (h : Alcanza programa s) :
    s=inicial ∨ s=⟨1,despues⟩ ∨ s=⟨2,despues⟩ := by
  induction h with
  | inicio => exact Or.inl rfl
  | sigue _ st ih =>
    rcases ih with rfl|rfl|rfl <;> simp [programa,paso,inicial,actualiza,despues] at st <;> grind [despues,inicial]

theorem positivo : Emite 501196 1 :=
  ⟨programa,⟨1,despues⟩,⟨2,despues⟩,decodificaLiteral,.sigue .inicio (by rfl),by rfl⟩

theorem espurio : ¬ Emite 501196 4194305 := by
  rintro ⟨pg,s,t,d,hs,st⟩
  rw [decodificaLiteral] at d
  cases d
  rcases estados hs with rfl|rfl|rfl <;> simp [paso,programa,despues,actualiza,inicial] at st

theorem bitComun (I Ib : Nat) (hI : I%2^24=8388609) (hIb : Ib%2^24=8388608) :
    (I &&& Ib)%2^24=2^23 ∧ I &&& Ib≠0 := by
  have e : (I &&& Ib)%2^24=2^23 := by
    rw [Nat.and_mod_two_pow,hI,hIb]
    decide
  exact ⟨e,by intro c;rw [c] at e; contradiction⟩

theorem reproduccion (I Ib : Nat) (hI : I%2^24=8388609) (hIb : Ib%2^24=8388608) :
    Emite 501196 1 ∧ ¬Emite 501196 4194305 ∧ (I &&& Ib)%2^24=2^23 ∧ I &&& Ib≠0 :=
  ⟨positivo,espurio,bitComun I Ib hI hIb⟩

theorem desdeOriginal (I Ib : Nat) (hI : I%16777216=1) (hIb : Ib%16777216=0)
    (margen : 21796531208192≤Ib) :
    Emite 501196 1 ∧ ¬Emite 501196 4194305 ∧
    ((I+21796531208192) &&& (Ib-21796531208192))%2^24=2^23 ∧
    ((I+21796531208192) &&& (Ib-21796531208192))≠0 := by
  apply reproduccion
  · change (I+21796531208192)%16777216=8388609
    omega
  · change (Ib-21796531208192)%16777216=8388608
    omega

#print axioms reproduccion
#print axioms desdeOriginal
end H23.Contraejemplo
