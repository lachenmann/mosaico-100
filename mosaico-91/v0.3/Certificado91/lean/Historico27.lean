import Cambio27
import Paridad
namespace E27.Historico
open E27.Cambio H23.Puerto H100.H22B
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def Modelo (a m J : Nat) : Prop :=
  ∃ d : Datos29, Pos29 d ∧ Eqs102 (a:Int) (m:Int) (J:Int) d

theorem corrige {a b J : Nat} (ha : 1<a) :
    Modelo a (a+2*b) J ↔ ∃ d, Literal102 (a-1) b (J:Int) d := by
  have h1 : a-1+1=a := by omega
  have h2 : a-1+2*b+1=a+2*b := by omega
  unfold Modelo Literal102
  rw [h1,h2]

theorem ajuste : Exacta Modelo := by
  intro a b J hj ha
  rw [corrige (by omega)]
  rw [Mosaico97.puerto_iff_par (a-1) b (J:Int) (by omega) (by omega) (by omega)]
  unfold Ajustado
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by exact_mod_cast hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by exact_mod_cast hk⟩

theorem anterior {i p : Nat} (hi : 0<i) (hp : 0<p) :
    H11.Fuente.Emite i p ↔ Tabla (E23.Puerto.clave E26.Realiza.realiza) Modelo (2*Etapa15.q i) p :=
  equivalencia ajuste hi hp

#print axioms corrige
#print axioms ajuste
#print axioms anterior
end E27.Historico
