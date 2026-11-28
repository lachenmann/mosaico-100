import Filas104
import Celdas104
namespace H22.Pistas.Hileras
open H2.FichasE H22.Pistas.Filas H22.Pistas.Campos H22.Pistas.Celdas
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def perfil (f : Ficha) :=
  (f.este=0 → f.sur=0) ∧ (f.oeste=124 ↔ 6<f.norte) ∧
  (f.sur≠0 → (6<f.sur ↔ f.oeste=0 ∨ 6<f.norte))

private theorem perfiles {f : Ficha} (hf : f∈tabla) : perfil f := by
  unfold perfil
  have fin : tabla.all (fun t => decide ((t.este=0 → t.sur=0) ∧ (t.oeste=124 ↔ 6<t.norte) ∧
      (t.sur≠0 → (6<t.sur ↔ t.oeste=0 ∨ 6<t.norte))))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp fin _ hf)

private theorem minima {N : Nat} {t : Nat → Ficha} (ex : ∃ j<N, senal (t j)) :
    ∃ j<N, senal (t j) ∧ ∀ i<j, ¬senal (t i) := by
  obtain ⟨n,hn,sn⟩ := ex
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i<n, senal (t i)
    · obtain ⟨i,ib,si⟩ := h
      exact ih i ib (by omega) si
    · exact ⟨n,hn,sn,fun i hi s => h ⟨i,hi,s⟩⟩

theorem primeraMarca {w N raw t} (r : Raster w N raw t) (bits : ∀ i<w,raw i≤1) :
    ∃ j<N, senal (t j) ∧ w≤j ∧ j%w=0 ∧ ∀ i, 0<i → i≤j → i%w=0 → (t i).oeste=124 := by
  obtain ⟨j,jn,js,min⟩ := minima (senalAceptante r)
  have hw := r.ancho
  have bueno (i : Nat) (hi : i<j) : (t i).sur≠0 ∧ (t i).este≠5 := by
    induction i with
    | zero =>
      have no := min _ hi
      have z := r.horizontal 0 (by omega)
      simp at z
      have regla := of_decide_eq_true (List.all_eq_true.mp rastreable _ (r.legal 0 (by omega)))
      unfold sigue at regla
      exact ⟨fun h => (regla (Or.inl h)).elim (by omega) no,fun h => (regla (Or.inr h)).elim (by omega) no⟩
    | succ i ih =>
      have antes := ih (by omega)
      have no := min _ hi
      have hor := r.horizontal (i+1) (by omega)
      simp at hor
      have regla := of_decide_eq_true (List.all_eq_true.mp rastreable _ (r.legal (i+1) (by omega)))
      unfold sigue at regla
      exact ⟨fun h => (regla (Or.inl h)).elim (by omega) no,fun h => (regla (Or.inr h)).elim (by omega) no⟩
  have oeste (i : Nat) (hi : i≤j) : (t i).oeste=0 ↔ i=0 := by
    rw [r.horizontal i (by omega)]
    split
    · simp_all
    · rename_i nz
      have prev := (bueno (i-1) (by omega)).1
      have per := (perfiles (r.legal (i-1) (by omega))).1
      simp_all
  have cab (i : Nat) (hi : i≤j) : 6<(t i).norte ↔ 0<i ∧ i%w=0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      rw [r.vertical i (by omega)]
      by_cases bajo : i<w
      · rw [if_pos bajo,Nat.mod_eq_of_lt bajo]
        have := bits i bajo
        omega
      · rw [if_neg bajo]
        have ant : i-w<i := by omega
        have aa := (perfiles (r.legal (i-w) (by omega))).2.2 (bueno _ (by omega)).1
        rw [aa,oeste _ (by omega),ih (i-w) ant (by omega)]
        have md : i%w=(i-w)%w := by
          conv => lhs; rw [show i=i-w+w by omega,Nat.add_mod_right]
        by_cases eq : i=w <;> simp_all <;> omega
  have alta : 6<(t j).norte := by rcases js with h|h <;> omega
  obtain ⟨jp,jm⟩ := (cab j (by omega)).mp alta
  have ge : w≤j := by
    by_cases h : j<w
    · rw [Nat.mod_eq_of_lt h] at jm; omega
    · omega
  exact ⟨j,jn,js,ge,jm,fun i ip il md => (perfiles (r.legal i (by omega))).2.1.mpr ((cab i il).mpr ⟨ip,md⟩)⟩

#print axioms primeraMarca
end H22.Pistas.Hileras
