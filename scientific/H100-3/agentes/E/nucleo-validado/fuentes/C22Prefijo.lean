import H2FilaBits

namespace H22.Prefijo
open H2.FichasE H2.FilaE
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def acepta (f : Ficha) : Prop := f.norte=427 ∨ f.norte=428
instance (f : Ficha) : Decidable (acepta f) := inferInstanceAs (Decidable (_ ∨ _))

def deuda (s : Nat) := if 6≤s then (s-6)%39+1 else 0
def marca (n : Nat) := if n=3 ∨ n=4 then 1 else 0

theorem propiedades (f : Ficha) (hf : f∈literal) :
    0<f.norte ∧ (f.oeste=0 ↔ 4<f.norte) ∧
    (f.sur=0 ∨ (4<f.sur ↔ 4<f.norte)) ∧
    ((f.sur=0 ∨ f.este=5) → (f.oeste=0 ∧ acepta f) ∨ f.oeste=5) ∧
    (f.oeste>0 → deuda f.este=deuda f.oeste-marca f.norte) ∧
    (marca f.norte=1 → f.oeste≠2 ∧ f.oeste≠3) ∧ f.este≤122 ∧
    (f.norte≤4 → f.sur≠0 → marca f.sur=marca f.norte) := by
  have c : literal.all (fun f => decide (0<f.norte ∧ (f.oeste=0 ↔ 4<f.norte) ∧
      (f.sur=0 ∨ (4<f.sur ↔ 4<f.norte)) ∧
      ((f.sur=0 ∨ f.este=5) → (f.oeste=0 ∧ acepta f) ∨ f.oeste=5) ∧
      (f.oeste>0 → deuda f.este=deuda f.oeste-marca f.norte) ∧
      (marca f.norte=1 → f.oeste≠2 ∧ f.oeste≠3) ∧ f.este≤122 ∧
      (f.norte≤4 → f.sur≠0 → marca f.sur=marca f.norte))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp c) f hf)

/-- El prefijo puede acabar en mitad de una fila. -/
structure Observado (N b : Nat) (top : Nat → Nat) (f : Nat → Ficha) : Prop where
  cabe : b≤N
  ancho : 0<b
  tec : ∀ i<b, 4<top i ↔ i=0
  legal : ∀ i<N, f i∈literal
  horizontal : ∀ i<N, (f i).oeste=if i=0 then 0 else (f (i-1)).este
  vertical : ∀ i<N, (f i).norte=if i<b then top i else (f (i-b)).sur
  testigo : (f (N-b)).sur=0

theorem cabeceras {N b top f} (P : Observado N b top f) (i : Nat) (hi : i<N) :
    (f i).oeste=0 ↔ i%b=0 := by
  rw [(propiedades _ (P.legal i hi)).2.1]
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases z : i<b
    · rw [P.vertical i hi,if_pos z,P.tec i z,Nat.mod_eq_of_lt z]
    · have pb := P.ancho
      have s : i-b<i := by omega
      have l : i-b<N := by omega
      have v := P.vertical i hi
      rw [if_neg z] at v
      have p := (propiedades _ (P.legal i hi)).1
      obtain h|h := (propiedades _ (P.legal _ l)).2.2.1
      · omega
      · have md : i%b=(i-b)%b := by
          have eq : i=(i-b)+b := by omega
          conv => lhs; rw [eq,Nat.add_mod_right]
        rw [v,h,ih _ s l,md]

theorem origen {N b top f} (P : Observado N b top f) (i : Nat) (hi : i<N)
    (h : (f i).sur=0 ∨ (f i).este=5) :
    ∃ j≤i, j%b=0 ∧ acepta (f j) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases (propiedades _ (P.legal i hi)).2.2.2.1 h with ⟨w,a⟩|w
    · exact ⟨i,by omega,(cabeceras P i hi).mp w,a⟩
    · have hor := P.horizontal i hi
      have nz : i≠0 := by rintro rfl; simp at hor; omega
      rw [if_neg nz] at hor
      obtain ⟨j,jle,jm,ja⟩ := ih (i-1) (by omega) (by omega) (Or.inr (hor.symm.trans w))
      exact ⟨j,by omega,jm,ja⟩

/-- Una cabecera aceptante tiene delante sólo filas completas y cerradas.
Elige la primera, de modo que éstas tampoco tienen sur cero. -/
theorem recupera {N b top f} (P : Observado N b top f) :
    ∃ j<N, j%b=0 ∧ acepta (f j) ∧
      (∀ i<j, (f i).sur≠0 ∧ ¬acepta (f i)) ∧
      (∀ i, 0<i → i≤j → i%b=0 → (f (i-1)).este=0) := by
  have hb := P.ancho
  have lim := P.cabe
  obtain ⟨j,jl,jm,ja⟩ := origen P (N-b) (by omega) (.inl P.testigo)
  let B (i : Nat) := i<N ∧ i%b=0 ∧ acepta (f i)
  have ex : ∃ i, B i := ⟨j,by omega,jm,ja⟩
  have minimo (n : Nat) (hn : B n) : ∃ t, B t ∧ ∀ m<t, ¬B m := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases menor : ∃ m<n, B m
      · obtain ⟨m,mn,hm⟩ := menor
        exact ih m mn hm
      · exact ⟨n,hn,fun m hm h => menor ⟨m,hm,h⟩⟩
  obtain ⟨n,hn⟩ := ex
  obtain ⟨t,⟨tl,tm,ta⟩,mt⟩ := minimo n hn
  refine ⟨t,tl,tm,ta,?_,?_⟩
  · intro i il
    have inside : i<N := by omega
    constructor
    · intro z
      obtain ⟨u,ul,um,ua⟩ := origen P i inside (.inl z)
      exact mt u (by omega) ⟨by omega,um,ua⟩
    · intro a
      have north : 4<(f i).norte := by rcases a with h|h <;> omega
      have west := (propiedades _ (P.legal i inside)).2.1.mpr north
      exact mt i il ⟨inside,(cabeceras P i inside).mp west,a⟩
  · intro i pos li md
    have inside : i<N := by omega
    have w := (cabeceras P i inside).mpr md
    have h := P.horizontal i inside
    rw [if_neg (by omega : i≠0)] at h
    exact h.symm.trans w

#print axioms recupera
end H22.Prefijo
