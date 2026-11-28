import CircuitoBits

namespace H100.Circuito.Sufijo
open H100.Circuito

/- El bit i del certificado señala que el hilo i necesita signo en el cono.
   Cada regla y la presencia de ambos puertos se comprueban en el núcleo. -/
private def mascaraCono : Nat := 0x7fffffffffffffffffffffffffffffffffffffffc0007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8007c08811020007e0420400fc080e0400f0220440881060418106040781081102102204204408810604181060400c08408001f810060420401c08003fe04204003f020000f81001f0200781018108100e04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0200000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c
private def marcado (i : Nat) := mascaraCono.testBit i

private def justifica : Nodo → Bool
  | .cte _ => true
  | .suma a b | .prod a b => marcado a && marcado b
  | .resta a b => decide (2 ≤ a ∧ a < 595 ∧ b = 596)
  | .var _ => false

private noncomputable def localSigno (i : Nat) :=
  if marcado i then
    if 2 ≤ i ∧ i < 595 then true
    else if i = 601 ∨ i = 609 then true
    else justifica (json i)
  else true

set_option maxHeartbeats 0
set_option maxRecDepth 16384
private theorem chequeo : todos localSigno 12 0 = true := by rfl
private theorem puertos_marcados : marcado 3098 = true ∧ marcado 3274 = true := by decide

private theorem lecturaNodo (σ : String → Int) (i : Nat) (n : Nodo) (h : json i = n) :
    W σ i = n.eval σ (W σ) := h ▸ valor_ec json σ i (json_ordenado i)

private theorem unoReal (σ : String → Int) : W σ 596 = 1 :=
  lecturaNodo σ 596 (.cte 1) (by rfl)

private theorem calendarioSignos (σ : String → Int) (cs : satisface json salidasJSON σ)
    (pos : ∀ i, 2 ≤ i → i < 595 → 0 < W σ i) :
    0 ≤ W σ 601 ∧ 0 ≤ W σ 609 := by
  have g597 : W σ 597 = 2 := lecturaNodo σ 597 (.cte 2) (by rfl)
  have g599 : W σ 599 = W σ 2 * W σ 597 := lecturaNodo σ 599 (.prod 2 597) (by rfl)
  have g601 : W σ 601 = W σ 599 - W σ 596 := lecturaNodo σ 601 (.resta 599 596) (by rfl)
  have g602 : W σ 602 = W σ 5 * W σ 601 := lecturaNodo σ 602 (.prod 5 601) (by rfl)
  have g607 : W σ 607 = W σ 5 - W σ 4 := lecturaNodo σ 607 (.resta 5 4) (by rfl)
  have g609 : W σ 609 = W σ 603 - W σ 607 := lecturaNodo σ 609 (.resta 603 607) (by rfl)
  have he : W σ 602 = W σ 603 := by
    have h := cs 1 (by decide)
    have hf : salidasJSON.leer 1 = (602,603) := by rfl
    simpa only [hf] using h
  have hH := pos 2 (by decide) (by decide)
  have hT := pos 4 (by decide) (by decide)
  have hR := pos 5 (by decide) (by decide)
  have hb : 1 ≤ W σ 601 := by rw [g601,g599,g597,unoReal]; omega
  have hr := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hR)
  rw [Int.mul_one, ←g602, he] at hr
  rw [g609,g607]
  omega

private theorem signo (σ : String → Int) (cs : satisface json salidasJSON σ)
    (pos : ∀ i, 2 ≤ i → i < 595 → 0 < W σ i)
    (i : Nat) (hi : i < 4096) (hm : marcado i = true) : 0 ≤ W σ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hv : 2 ≤ i ∧ i < 595
    · exact Int.le_of_lt (pos i hv.1 hv.2)
    by_cases he : i = 601 ∨ i = 609
    · rcases he with rfl | rfl
      · exact (calendarioSignos σ cs pos).1
      · exact (calendarioSignos σ cs pos).2
    have h := todos_correcto 12 0 i chequeo (by omega) (by omega)
    simp only [localSigno, hm, hv, he, ite_true, ite_false] at h
    have ho := json_ordenado i
    change 0 ≤ valor json σ i
    rw [valor_ec json σ i ho]
    cases hn : json i with
    | var x => simp [hn,justifica] at h
    | cte z => simp [Nodo.eval]
    | resta a b =>
      simp only [hn,justifica,decide_eq_true_eq] at h
      obtain ⟨lo,hi,rfl⟩ := h
      change 0 ≤ W σ a - W σ 596
      have ha := pos a lo hi
      rw [unoReal]
      omega
    | suma a b =>
      simp only [hn,justifica,Bool.and_eq_true] at h
      simp only [hn,Nodo.orden,decide_eq_true_eq] at ho
      exact Int.add_nonneg (ih a ho.1 (by omega) h.1) (ih b ho.2 (by omega) h.2)
    | prod a b =>
      simp only [hn,justifica,Bool.and_eq_true] at h
      simp only [hn,Nodo.orden,decide_eq_true_eq] at ho
      exact Int.mul_nonneg (ih a ho.1 (by omega) h.1) (ih b ho.2 (by omega) h.2)

theorem signosPuertos (σ : String → Int) (cs : satisface json salidasJSON σ)
    (pos : ∀ i, 2 ≤ i → i < 595 → 0 < W σ i) : 0 ≤ W σ 3098 ∧ 0 ≤ W σ 3274 :=
  ⟨signo σ cs pos _ (by decide) puertos_marcados.1, signo σ cs pos _ (by decide) puertos_marcados.2⟩

theorem bitsSinHipotesisDeSigno (e p : Int) (w : Fin 593 → Int) (hw : ∀ k, 0 < w k)
    (cs : satisface json salidasJSON (fun x => vector e p w (indice.buscar x))) :
    let σ := fun x => vector e p w (indice.buscar x)
    (W σ 523).toNat = 2^((W σ 3098).toNat + (W σ 3274).toNat + 1) ∧
    (W σ 3098).toNat &&& (W σ 3274).toNat = 0 := by
  let σ := fun x => vector e p w (indice.buscar x)
  have pos (i : Nat) (lo : 2 ≤ i) (hi : i < 595) : 0 < W σ i := by
    rw [show W σ i = vector e p w i from entrada_arbitraria _ i hi]
    have hlim : i-2 < 593 := by omega
    simpa [vector, (show i ≠ 0 by omega), (show i ≠ 1 by omega), hlim]
      using hw ⟨i-2,hlim⟩
  obtain ⟨hl,hr⟩ := signosPuertos σ cs pos
  exact bitsDelJSON σ cs (fun i lo hi => pos i (by omega) hi) hl hr

#print axioms chequeo
#print axioms signosPuertos
#print axioms bitsSinHipotesisDeSigno
end H100.Circuito.Sufijo
