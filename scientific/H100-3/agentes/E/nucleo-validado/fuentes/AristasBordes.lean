import AristasCamino

namespace H12.Aristas
open H11.REGSublistas (Balances subsuma ramaCero)
open H11.Trayectoria (bit)
open H11.Balance (aumentar disminuir)

/-- Las obligaciones de flujo solamente para las 213 etiquetas y los 40 registros almacenados. -/
def BalancesFinitos (e p B n : Nat) (M X V : Nat → Nat) : Prop :=
  (∀ l < 213, subsuma ids M (fun j => decide ((arista j).origen=l)) + B^n*bit 211 l =
    bit 0 l+B*subsuma ids M (fun j => decide ((arista j).destino=l))) ∧
  (∀ r < 40, X r+B*subsuma ids M (fun j => decide (disminuir (arista j).op r=1)) =
    inicial e p r+B*(V r+subsuma ids M (fun j => decide (aumentar (arista j).op r=1)))) ∧
  (∀ r < 40, X r &&& ((B-1)*subsuma ids M (fun j => ramaCero (arista j).op r))=0)

private theorem vacia (M : Nat → Nat) (f : Nat → Bool) (h : ∀ j∈ids, f j=false) :
    subsuma ids M f = 0 := by
  have hf : ids.filter f = [] := List.filter_eq_nil_iff.mpr (fun a ha => by simp [h a ha])
  simp [subsuma,hf]

theorem balancesFinitosIff (e p B n : Nat) (M X V : Nat → Nat)
    (restringidos : ∀ r, 40≤r → X r=0 ∧ V r=0) :
    BalancesFinitos e p B n M X V ↔ Balances B n 0 211 ids M arista X V (inicial e p) := by
  constructor
  · rintro ⟨hc,hr,hg⟩
    have bound (j : Nat) (hj : j∈ids) := List.all_eq_true.mp cotasTabla (arista j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
    have extras (r : Nat) (h : 40≤r) (j : Nat) (hj : j∈ids) :
      disminuir (arista j).op r=0 ∧ aumentar (arista j).op r=0 ∧ ramaCero (arista j).op r=false := by
      have q := bound j hj
      simp only [acotada,Bool.and_eq_true] at q
      have lim := q.2
      cases op : (arista j).op with
      | salto => simp [disminuir,aumentar,ramaCero]
      | cero i | dec i | inc i =>
        simp [op] at lim
        simp [disminuir,aumentar,ramaCero,show r≠i by omega,show i≠r by omega]
    refine ⟨?_,?_,?_⟩
    · intro l
      by_cases h : l<213
      · exact hc l h
      · have vacO := vacia M (fun j => decide ((arista j).origen=l)) (by
          intro j hj; have q := bound j hj
          simp only [acotada,Bool.and_eq_true,decide_eq_true_eq] at q
          simp [show (arista j).origen≠l by omega])
        have vacD := vacia M (fun j => decide ((arista j).destino=l)) (by
          intro j hj; have q := limiteDestino hj
          simp [show (arista j).destino≠l by omega])
        simp [vacO,vacD,bit,show 211≠l by omega,show 0≠l by omega]
    · intro r
      by_cases h : r<40
      · exact hr r h
      · have vacD := vacia M (fun j => decide (disminuir (arista j).op r=1)) (by
          intro j hj; simp [(extras r (by omega) j hj).1])
        have vacA := vacia M (fun j => decide (aumentar (arista j).op r=1)) (by
          intro j hj; simp [(extras r (by omega) j hj).2.1])
        obtain ⟨hx,hv⟩ := restringidos r (by omega)
        simp [vacD,vacA,hx,hv,inicial,show r≠0 by omega,show r≠1 by omega]
    · intro r
      by_cases h : r<40
      · exact hg r h
      · rw [(restringidos r (by omega)).1]; simp
  · rintro ⟨hc,hr,hg⟩
    exact ⟨fun l _ => hc l,fun r _ => hr r,fun r _ => hg r⟩

#print axioms balancesFinitosIff
end H12.Aristas
