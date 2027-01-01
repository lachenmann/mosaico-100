import CintaMaquina
import UnivRegistro

/- Dos sentidos de la simulación y traducción efectiva a la numeración de H100.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace FJ10.Cinta
open FJ10.Univ Cmd H11.Fuente
set_option maxHeartbeats 2000000
variable {n : Nat}

theorem ejecuta (M : Maquina n) (s : Cfg n) :
    Via (tabla M) (entrada M) (entrada M s.q.val) (regs s)
      (ir (paso M s).q.val) (regs (paso M s)) (eventos M s) := by
  have e : entrada M s.q.val = quita 2 (fun b => accion (M s.q b)) := by
    simp [entrada, s.q.isLt]
  have h := (cubre M s.q).2
  rw [e] at h ⊢
  have a := desapilar (entrada M) (der (numero s.l) s.a) h s.r
  have v := movimiento (entrada M) (M s.q (s.r.headD false)) (cabe_quita h _)
    s.l s.r.tail s.a
  have ee (d : Accion n) : (aplicar d s.l s.r.tail s.a).q = d.estado := by
    unfold aplicar
    split <;> rfl
  unfold paso
  rw [ee]
  exact a.trans v

theorem simula (M : Maquina n) (p : Nat) :
    Produce (traduce M) p ↔ enumera M p := by
  refine simulacion (P:=traduce M)
    (fun t => pos (tabla M) (ir (instante M t).q.val))
    (fun t => regs (instante M t))
    (fun t => eventos M (instante M t)) ?_ ?_ ?_ p
  · change pos (tabla M) (ir 0) = 0
    simp [pos,tabla]
  · funext i
    simp [instante,regs,numero,banco]
  · intro t
    let s := instante M t
    refine ⟨pos (tabla M) (entrada M s.q.val), regs s, ?_, ejecuta M s⟩
    exact Paso.cero (r:=0) (p:=pos (tabla M) (entrada M s.q.val))
      (lee (entrada M) (cubre M s.q).1) rfl

def indiceTM (M : Maquina n) : Nat := FJ10.Univ.codigo (traduce M)
theorem emite_iff (M : Maquina n) :
    0 < indiceTM M ∧ ∀ p, enumera M p ↔ Emite (indiceTM M) p := by
  obtain ⟨hp,h⟩ := FJ10.Univ.compila (traduce M) (bien M)
  exact ⟨hp,fun p => (simula M p).symm.trans (h p)⟩

theorem universal (W : Nat → Prop) (hw : CE W) :
    ∃ e : Nat, 0 < e ∧ ∀ p : Nat, 0<p → (W p ↔ Emite e p) := by
  obtain ⟨m,M,h⟩ := hw
  obtain ⟨hpos,he⟩ := emite_iff M
  exact ⟨indiceTM M,hpos,fun p hp => (h p hp).trans (he p)⟩

#print axioms simula
#print axioms emite_iff
#print axioms universal
end FJ10.Cinta
