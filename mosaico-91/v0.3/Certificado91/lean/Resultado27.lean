import Nucleo27
import Mapa27
namespace E27.Resultado
open FJ10.Resultado H11.Fuente Etapa15
open E27.Cambio E27.Terminal E27.Formal E26.Constantes E26.Realiza
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

noncomputable def mosaico : Sistema := sistema (E23.Puerto.clave E26.Realiza.realiza)

theorem reconoce {i p : Nat} (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ mosaico.admite (2*q i) p :=
  (E27.Nucleo.literal hi hp).trans (traduce _ _ _)

theorem porMaquina {n : Nat} (M : FJ10.Cinta.Maquina n) :
    0 < 2*q (FJ10.Cinta.indiceTM M) ∧ ∀ p, 0 < p →
      (FJ10.Cinta.enumera M p ↔ mosaico.admite (2*q (FJ10.Cinta.indiceTM M)) p) := by
  obtain ⟨he,h⟩ := FJ10.Cinta.emite_iff M
  exact ⟨Nat.mul_pos (by decide) (qpos _), fun p hp => (h p).trans (reconoce he hp)⟩

theorem universal91 : mosaico.universal := by
  intro W hw
  obtain ⟨i,hi,h⟩ := FJ10.Cinta.universal W hw
  exact ⟨2*q i,Nat.mul_pos (by decide) (qpos i),fun p hp => (h p hp).trans (reconoce hi hp)⟩

theorem formato91 : mosaico.correcto := formato listaPos

theorem coste91 : mosaico.coste=91 := rfl

theorem mejora :
    mosaico.correcto ∧ mosaico.universal ∧
    mosaico.n=104 ∧ mosaico.constantes.length=9 ∧
    (mosaico.filas.filter (fun r => r.suma)).length=38 ∧
    (mosaico.filas.filter (fun r => !r.suma)).length=53 ∧
    mosaico.coste=91 ∧ mosaico.coste<92 ∧ 100-mosaico.coste=9 :=
  ⟨formato91,universal91,rfl,rfl,rfl,rfl,coste91,by have h:=coste91; omega,by have h:=coste91; omega⟩

theorem cota91 : Cota 91 :=
  ⟨mosaico,formato91,universal91,by have h:=coste91; omega⟩

theorem sigma : ∃ s : Nat, Cota s ∧ (∀ k, Cota k → s ≤ k) ∧ s ≤ 91 ∧ s < 100 := by
  have menor : ∀ n : Nat, Cota n → ∃ s, Cota s ∧ ∀ k, Cota k → s ≤ k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases h : ∃ k, k < n ∧ Cota k
      · obtain ⟨k, hk, hc⟩ := h
        exact ih k hk hc
      · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt fun hlt => h ⟨k,hlt,hk⟩⟩
  obtain ⟨s,hs,h⟩ := menor 91 cota91
  have hle := h 91 cota91
  exact ⟨s,hs,h,hle,by omega⟩

theorem positivo : mosaico.admite (2*q 29880) 1 :=
  (reconoce (by decide) (by decide)).mp H11.Fuente.ejemplo

theorem vacio {p : Nat} (hp : 0<p) : ¬ mosaico.admite (2*q 1) p := by
  rw [← reconoce (by decide) hp]
  exact invalidoSilencioso 1 p (by decide)

#print axioms reconoce
#print axioms porMaquina
#print axioms universal91
#print axioms formato91
#print axioms coste91
#print axioms mejora
#print axioms cota91
#print axioms sigma
#print axioms positivo
#print axioms vacio
end E27.Resultado
