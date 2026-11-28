import AristasLectura
import PrefijoBandas
import CircuitoCalendario
import Corte

namespace H12.Aristas
open H100.Circuito
open H100.Circuito.Sufijo (W)
open H12.Prefijo (V)

private theorem baseLeida (σ : String → Int) : V σ 599=Prefijo.b σ := by
  have h := valor_ec json σ 599 (json_ordenado 599)
  have c : json 599 = .prod 2 597 := rfl
  rw [c] at h
  change V σ 599 = V σ 2*V σ 597 at h
  rw [Prefijo.v2] at h
  exact h.trans (Int.mul_comm _ _)

theorem paqueteDeExtremos (e p : Nat) (he : 0<e) (hp : 0<p) (w : Fin 593 → Int)
    (hw : ∀ j, 0 < w j) (cs : satisface json salidasJSON (Corte.Asignacion e p w))
    (perfil : Prefijo.Perfil (Corte.Asignacion e p w))
    (puertos : let σ := Corte.Asignacion (e:Int) (p:Int) w
      Prefijo.puertoL.eval σ=V σ 3098 ∧ Prefijo.puertoP.eval σ=V σ 3274) :
    let σ := Corte.Asignacion (e:Int) (p:Int) w
    ∃ d n, Paquete e p d n (leeM σ) (leeX σ 0) (leeX σ 1) (leeX σ 2) := by
  let σ := Corte.Asignacion (e:Int) (p:Int) w
  have ie : V σ 0 = (e:Int) := entrada_arbitraria _ 0 (by decide)
  have ip : V σ 1 = (p:Int) := entrada_arbitraria _ 1 (by decide)
  have pos (j : Nat) (lo : 2≤j) (hi : j<523) : 0<V σ j := by
    change 0<W (Corte.Asignacion e p w) j
    rw [Corte.hoja _ _ _ _ lo (by omega)]; apply hw
  obtain ⟨bits,width,height,wd,ht,wB,wN,wT⟩ :=
    H11.CircuitoCalendario.calendarioDelJSON e p (by omega) (by omega) w hw cs
  cases width with
  | zero => omega
  | succ d =>
    cases height with
    | zero => omega
    | succ n =>
      have base : Prefijo.b σ = ((2^(d+1):Nat):Int) := by
        rw [←baseLeida,Int.natCast_pow]
        exact wB
      have total : V σ 3=(((2^(d+1))^(n+1):Nat):Int) := by
        change V σ 3=(V σ 599)^(n+1) at wN
        simp only [wN,baseLeida,base,Int.natCast_pow]
      have pen : V σ 4=(((2^(d+1))^n:Nat):Int) := by
        change V σ 4=(V σ 599)^n at wT
        simp only [wT,baseLeida,base,Int.natCast_pow]
      have all := (Prefijo.disjuncionFormulas σ ((d+1)*(n+1)) perfil pos
        (by simpa only [Nat.pow_mul] using total)).mp (by rw [puertos.1,puertos.2]; exact bits)
      exact ⟨d,n,paqueteLeido e p d n σ perfil pos ie ip base total pen all.1 all.2.1 all.2.2⟩

#print axioms paqueteDeExtremos
end H12.Aristas
