import CircuitoSufijo

namespace H12.Corte
open H100.Circuito H100.Circuito.Sufijo

noncomputable abbrev Asignacion (e p : Int) (w : Fin 593 → Int) := fun x => vector e p w (indice.buscar x)
def Prefijo (σ : String → Int) := ∀ i < 378, fila σ i
def Anterior (i : Nat) : Prop := i < 523 ∨ 595 ≤ i ∧ i ≤ 3274
instance (i : Nat) : Decidable (Anterior i) := inferInstanceAs (Decidable (_ ∨ _))

private noncomputable def padres (i : Nat) : Bool :=
  if 595 ≤ i ∧ i ≤ 3274 then
    match json i with
    | .var _ => false
    | .cte _ => true
    | .suma a b | .resta a b | .prod a b => decide (Anterior a ∧ Anterior b)
  else true

private noncomputable def parAnterior (i : Nat) : Bool :=
  if i < 378 then decide (Anterior (salidasJSON.leer i).1 ∧ Anterior (salidasJSON.leer i).2)
  else true

set_option maxRecDepth 16384
set_option maxHeartbeats 0
private theorem ordenCorte : todos padres 12 0 = true := by rfl
private theorem paresCorte : todos parAnterior 9 0 = true := by rfl

theorem conserva (s t : String → Int) (hojas : ∀ i < 523, W s i = W t i)
    (i : Nat) (hi : Anterior i) : W s i = W t i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases hi with h | h
    · exact hojas i h
    have hc := todos_correcto 12 0 i ordenCorte (by omega) (by omega)
    simp only [padres, if_pos h] at hc
    have ho := json_ordenado i
    change valor json s i = valor json t i
    rw [valor_ec _ _ _ ho,valor_ec _ _ _ ho]
    cases hn : json i with
    | var x => simp [hn] at hc
    | cte k => rfl
    | suma a b | resta a b | prod a b =>
      simp only [hn,decide_eq_true_eq] at hc
      simp only [hn,Nodo.orden,decide_eq_true_eq] at ho
      simp only [Nodo.eval, show valor json s a = valor json t a from ih a ho.1 hc.1,
        show valor json s b = valor json t b from ih b ho.2 hc.2]

theorem conservaPrefijo (s t : String → Int) (hojas : ∀ i < 523, W s i = W t i) :
    Prefijo s ↔ Prefijo t := by
  have h (i : Nat) (hi : i < 378) : fila s i ↔ fila t i := by
    have hp := todos_correcto 9 0 i paresCorte (by omega) (by omega)
    simp only [parAnterior,hi,ite_true,decide_eq_true_eq] at hp
    simp only [fila, conserva s t hojas _ hp.1, conserva s t hojas _ hp.2]
  exact ⟨fun hs i hi => (h i hi).mp (hs i hi), fun ht i hi => (h i hi).mpr (ht i hi)⟩

theorem hoja (e p : Int) (w : Fin 593 → Int) (i : Nat) (lo : 2 ≤ i) (hi : i < 595) :
    W (Asignacion e p w) i = w ⟨i-2,by omega⟩ := by
  rw [show W (Asignacion e p w) i = vector e p w i from entrada_arbitraria _ i hi]
  simp [vector,show i≠0 by omega,show i≠1 by omega,show i-2<593 by omega]

theorem mismasHojas (e p : Int) (w v : Fin 593 → Int)
    (h : ∀ j : Fin 593, j.val<521 → w j=v j) (i : Nat) (hi : i<523) :
    W (Asignacion e p w) i = W (Asignacion e p v) i := by
  by_cases lo : 2 ≤ i
  · rw [hoja _ _ _ _ lo (by omega),hoja _ _ _ _ lo (by omega)]
    exact h _ (by simp; omega)
  · rw [show W (Asignacion e p w) i = vector e p w i from entrada_arbitraria _ i (by omega),
        show W (Asignacion e p v) i = vector e p v i from entrada_arbitraria _ i (by omega)]
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> rfl

#print axioms conservaPrefijo
end H12.Corte
