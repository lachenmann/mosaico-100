import Simula21
import MaquinaSimulacion
import Enlace92
namespace E21.Universal
open E19.Barrido E19.Contadores E19.Carga E19.Puente E21.Tabla
open E18.Cinta E18.Puente E16.Transporte H11.Fuente Etapa15
open Mosaico96 Mosaico96.Enlace Mosaico96.Enlace92

theorem interprete (i p : Nat) (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ E20.Par.aceptaDos maquina i p :=
  (H12.Maquina.emite_iff_acepta i p hi hp).trans (acepta i p).symm

abbrev universal := E20.Par.lectorPar maquina

theorem decodifica (i p : Nat) (hi : 0<i) (hp : 0<p) :
    Emite i p ↔ num universal (q i*p^2) :=
  (interprete i p hi hp).trans (E20.Par.decodifica maquina hi hp).symm

theorem imagen (v : Nat) :
    num universal v ↔ Recibe Emite v := by
  rw [E20.Par.exacta]
  constructor
  · rintro ⟨i,p,hi,hp,h,e⟩
    exact ⟨i,p,hi,hp,(interprete i p hi hp).mpr h,e⟩
  · rintro ⟨i,p,hi,hp,h,e⟩
    exact ⟨i,p,hi,hp,(interprete i p hi hp).mp h,e⟩

theorem ejecuta : Ejecuta (motor universal) :=
  (E20.Par.rondas maquina).mpr interprete

theorem cinta (ps : List Bool) :
    (∃ k, Admite (motor universal) ps k) ↔ Recibe Emite (numero ps) :=
  (lector universal ps).trans (imagen _)

theorem ida : Ida := @Mosaico96.Enlace92.necesario
theorem vuelta : Vuelta := @Mosaico96.Enlace92.suficiente

theorem cierre {i p : Nat} (hi : 0<i) (hp : 0<p) (umbral : Nat) :
    Emite i p ↔ ∃ r X bs, umbral<2^r ∧ 16<2^r ∧
      CierrePlano (motor universal) (2*q i*(p*p)) (2^r) X bs :=
  (decodifica i p hi hp).trans (E19.Puente.exacto universal ida vuelta hi hp umbral)

theorem anchos {i p : Nat} (hi : 0<i) (hp : 0<p) (h : Emite i p) (umbral : Nat) :
    ∃ w₀ : Nat, ∀ w ≥ w₀, ∃ bs : List Bool, bs.length=w ∧
      let B := 2^(w+1)
      umbral < B ∧ 16<B ∧ ∀ t : Nat, 0<t →
        CierrePlano (motor universal) (2*q i*(p*p)) B (semillas B (bs.map entero) + B^w*t) bs :=
  E19.Puente.grande universal vuelta hi hp ((decodifica i p hi hp).mp h) umbral

theorem ejemplo (u : Nat) : Logra universal 29880 1 u :=
  (cierre (i:=29880) (p:=1) (by decide) (by decide) u).mp H11.Fuente.ejemplo

theorem invalido {i p : Nat} (hi : 0<i) (hp : 0<p) (err : H11.Fuente.decodifica i=none)
    (u : Nat) : ¬Logra universal i p u :=
  fun h => invalidoSilencioso i p err ((cierre hi hp u).mpr h)

#print axioms interprete
#print axioms decodifica
#print axioms imagen
#print axioms ejecuta
#print axioms cinta
#print axioms ida
#print axioms vuelta
#print axioms cierre
#print axioms anchos
#print axioms ejemplo
#print axioms invalido
end E21.Universal
