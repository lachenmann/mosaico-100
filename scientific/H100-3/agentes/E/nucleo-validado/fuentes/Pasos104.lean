import Preludio104
namespace H22.Pistas.Pasos
open H22.Pistas

private theorem prefijos {s t : Estado} (h : Camino s t) :
    ∀ {v}, Camino s v → Camino t v ∨ Camino v t := by
  induction h with
  | refl s => intro v hv; exact Or.inl hv
  | @mas s t _ ih =>
    intro v hv
    cases hv with
    | refl => exact Or.inr (Camino.mas ‹_›)
    | mas hv' => exact ih hv'

theorem fijo {s : Estado} (h : s.pc<213) : paso s=s := by
  unfold paso
  split <;> first | rfl | omega

theorem absorbe {s t : Estado} (h : Camino s t) (f : s.pc<213) : t=s := by
  induction h with
  | refl => rfl
  | @mas s _ _ ih =>
    have eq := fijo f
    rw [ih (by rwa [eq]),eq]

theorem llegada {e p : Nat} {s : Estado}
    (tr : Camino ⟨213,(e+p)*(e+p)+e,0,0,0⟩ s) (fin : s.pc<213) :
    s=⟨0,e,p,0,0⟩ := by
  rcases prefijos tr (inversa e p) with a|a
  · exact (absorbe a fin).symm
  · exact absorbe a (show 0<213 by decide)

def Cabe (B : Nat) (s : Estado) := s.x<B ∧ s.k<B ∧ s.o<B ∧ s.t<B

inductive Traza (B : Nat) : Estado → Estado → Prop
  | fin (s : Estado) (h : Cabe B s) : Traza B s s
  | mas {s t} (h : Cabe B s) (prefijo : 213≤s.pc) (p : Traza B (paso s) t) : Traza B s t

private def limite (s : Estado) := s.x+s.k+s.o+s.t+1
private theorem cabe (s : Estado) : Cabe (limite s) s := by
  unfold Cabe limite; omega

theorem aumenta {B C : Nat} {s t : Estado} (r : Traza B s t) (le : B≤C) : Traza C s t := by
  have mono {a : Estado} (h : Cabe B a) : Cabe C a := by unfold Cabe at *; omega
  induction r with
  | fin s h => exact .fin s (mono h)
  | mas h p _ ih => exact .mas (mono h) p ih

theorem acota {s t : Estado} (r : Camino s t) : ∃ B, Traza B s t := by
  induction r with
  | refl s => exact ⟨_,.fin s (cabe s)⟩
  | @mas s t camino ih =>
    by_cases pc : 213≤s.pc
    · obtain ⟨B,h⟩ := ih
      have c := cabe s
      exact ⟨limite s+B,.mas (by unfold Cabe at *; omega) pc (aumenta h (by omega))⟩
    · have eq := fijo (show s.pc<213 by omega)
      have ht := absorbe camino (show (paso s).pc<213 by rw [eq]; omega)
      rw [ht,eq]
      exact ⟨_,.fin s (cabe s)⟩

theorem acotada (e p : Nat) : ∃ B, Traza B
    ⟨213,(e+p)*(e+p)+e,0,0,0⟩ ⟨0,e,p,0,0⟩ := acota (inversa e p)

#print axioms llegada
#print axioms acotada
end H22.Pistas.Pasos
