import AMLiteral
import Puente24
import ExtremoA

/- Corolarios posteriores al sello. Su estado efectivo se determina por el log,
   no por la mera presencia del fuente. No formalizan el compilador general. -/
namespace H103.A
open H11.Fuente H21.Enunciado

theorem teoremaPublicoAM (pg : List Instruccion) (hn : 0<pg.length)
    (hv : ∀ i ∈ pg, H24.Puente.valida pg.length i) (r p : Nat) (hp : 0<p) :
    H24.Puente.publicaP pg r p ↔
    ∃ w : Fin 145 → Positivo,
      H100AM.literal (H24.Puente.codigo (pg.map (H24.Puente.publica r))) p w := by
  exact (H24.Puente.proyecta pg hn hv r p).trans
    (H100AM.emision_literal _ p (H24.Puente.positiva _) hp)

theorem certificadoAM_replay (e p : Nat) (he : 0<e) (hp : 0<p) :
    (∃ w : Fin 145 → Positivo, H100AM.literal e p w) ↔
    ∃ pg n, decodifica e=some pg ∧ evento pg n=some p := by
  exact (H100AM.emision_literal e p he hp).symm.trans (emite_iff_replay e p)

#print axioms teoremaPublicoAM
#print axioms certificadoAM_replay
end H103.A
