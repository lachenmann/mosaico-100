import CircuitoSignos
import Enlace

namespace H11.CircuitoCalendario
open H100.Circuito H100.Circuito.Sufijo

private theorem nodo (σ : String → Int) (i : Nat) (n : Nodo) (h : json i = n) :
    W σ i = n.eval σ (W σ) := h ▸ valor_ec json σ i (json_ordenado i)

/-- Una solución del archivo concreto fuerza simultáneamente la disjunción y el calendario. -/
theorem calendarioDelJSON (e p : Int) (he : 0 < e) (hp : 0 < p)
    (w : Fin 593 → Int) (hw : ∀ k, 0 < w k)
    (cs : satisface json salidasJSON (fun x => vector e p w (indice.buscar x))) :
    let σ := fun x => vector e p w (indice.buscar x)
    ((W σ 3098).toNat &&& (W σ 3274).toNat = 0) ∧
      ∃ d h : Nat, 2 ≤ d ∧ 0 < h ∧ W σ 599 = (2:Int)^d ∧
        W σ 3 = (W σ 599)^h ∧ W σ 4 = (W σ 599)^(h-1) := by
  let σ := fun x => vector e p w (indice.buscar x)
  have pos (i : Nat) (lo : 2 ≤ i) (hi : i < 595) : 0 < W σ i := by
    rw [show W σ i = vector e p w i from entrada_arbitraria _ i hi]
    have lim : i-2 < 593 := by omega
    simpa only [vector, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show i ≠ 1 by omega), dite_eq_left lim]
      using hw ⟨i-2,lim⟩
  have par0 : W σ 0 = e := entrada_arbitraria _ 0 (by decide)
  have par1 : W σ 1 = p := entrada_arbitraria _ 1 (by decide)
  have ec (i a b : Nat) (hi : i < 424) (h : salidasJSON.leer i = (a,b)) : W σ a = W σ b := by
    simpa only [h] using cs i hi
  have uno : W σ 596 = 1 := nodo σ _ (.cte 1) rfl
  have m : W σ 598 = 315 := nodo σ _ (.cte 315) rfl
  have g600 : W σ 600 = W σ 4 * W σ 599 := nodo σ _ (.prod 4 599) rfl
  have g601 : W σ 601 = W σ 599 - W σ 596 := nodo σ _ (.resta 599 596) rfl
  have g602 : W σ 602 = W σ 5 * W σ 601 := nodo σ _ (.prod 5 601) rfl
  have g603 : W σ 603 = W σ 3 - W σ 596 := nodo σ _ (.resta 3 596) rfl
  have g604 : W σ 604 = W σ 598 + W σ 0 := nodo σ _ (.suma 598 0) rfl
  have g605 : W σ 605 = W σ 1 + W σ 604 := nodo σ _ (.suma 1 604) rfl
  have g606 : W σ 606 = W σ 599 - W σ 605 := nodo σ _ (.resta 599 605) rfl
  have g3444 : W σ 3444 = W σ 594 * W σ 3 := nodo σ _ (.prod 594 3) rfl
  have s := ec 0 3 600 (by decide) rfl
  have r := ec 1 602 603 (by decide) rfl
  have a := ec 2 606 6 (by decide) rfl
  have q := ec 423 523 3444 (by decide) rfl
  rw [g600,Int.mul_comm] at s
  rw [g602,g601,g603,uno] at r
  rw [g606,g605,g604,m,par0,par1] at a
  rw [g3444,Int.mul_comm] at q
  have width := pos 6 (by decide) (by decide)
  have bits := bitsSinHipotesisDeSigno e p w hw cs
  exact Enlace.calendarioEntero (W σ 599) (W σ 3) (W σ 4) (W σ 5) (W σ 523)
    (W σ 594) _ _ (by omega) (pos 3 (by decide) (by decide))
    (pos 4 (by decide) (by decide)) (pos 5 (by decide) (by decide))
    (pos 523 (by decide) (by decide)) (pos 594 (by decide) (by decide)) s r q
    ((Enlace.bitsConPell ..).mpr bits)

#print axioms calendarioDelJSON
end H11.CircuitoCalendario
