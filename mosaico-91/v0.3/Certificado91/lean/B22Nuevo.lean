import B22Guarda
import Calendario22

namespace H100.H22B
open H100.B4 H100.H2B

theorem puertoNuevo_iff (a b : Nat) (J : Int) (ha : 0<a) (hJ : 0<J)
    (lim : J≤((a+1:Nat):Int)) :
    PuertoNuevo a b J ↔ a &&& b=0 ∧ ∃ k : Nat, J=(2:Int)^k := by
  let m := a+2*b+1
  let n := a+1
  constructor
  · rintro ⟨t,h,q,f,⟨_,g⟩,_,core⟩
    obtain ⟨bits,ef⟩ := (tronco_iff a b ha t h (J*q) (J*f) g).mp core
    obtain ⟨_,_,_,hn,eh⟩ := g
    have hv : J ∣ h := ⟨(m:Int)*q,by change h=(m:Int)*(J*q) at eh; grind⟩
    exact ⟨bits,H22.Calendario.sonido J t h (D ((m:Int)+1)) n hJ hv
      (by change t*t=D ((m:Int)+1)*h*h+1 at hn; grind) ⟨f,ef.symm⟩⟩
  · rintro ⟨bits,hk⟩
    obtain ⟨t,h,q,g⟩ := guardaNueva_completa m J (by dsimp [m]; omega) hk
    obtain ⟨f,ef⟩ := H22.Calendario.completo J t n lim hk
    have ht := g.2.1
    have hp := Int.pow_pos (m:=n) (show 0<2*t by omega)
    have hf := cociente_pos hp hJ ef
    exact ⟨t,h,q,f,g,hf,(tronco_iff a b ha t h (J*q) (J*f) g.2).mpr ⟨bits,ef.symm⟩⟩

#print axioms puertoNuevo_iff
end H100.H22B
