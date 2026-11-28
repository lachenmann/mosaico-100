import A21Historia

namespace H21.Fichas
open H100.Interprete

inductive FilasMarcadas : Nat → List Nat → List Nat → Prop where
  | fin (xs) : FilasMarcadas 0 xs xs
  | paso {h xs ys zs} : (∀ n∈xs.tail, n≤4) → Fila xs ys →
      FilasMarcadas h ys zs → FilasMarcadas (h+1) xs zs

theorem interioresEstado (k : Nat) (s : Estado) (n : Nat) (hn : n∈(filaEstado k s).tail) :
    n≤4 := by
  change n∈H2.FilaE.normales (bloque k (s.reg 0)).2 ++ H2.FilaE.bandas (tramo k s.reg 1 39) at hn
  rcases List.mem_append.mp hn with hn|hn
  · exact (H2.Escaner.norteNormal _ _ hn).2
  · exact (H2.Escaner.norteBanda _ _ hn).2

theorem marcaHistoria {k h : Nat} {s : Estado} (pc : s.pc<213) (hc : Cabe k s.reg)
    (hs : Filas h (filaEstado k s) (List.replicate (40*(k+1)) 0)) :
    FilasMarcadas h (filaEstado k s) (List.replicate (40*(k+1)) 0) := by
  induction h generalizing s with
  | zero =>
    have ident {u v : List Nat} (d : Filas 0 u v) : u=v := by cases d; rfl
    rw [ident hs]; exact .fin _
  | succ h ih =>
    cases hs with
    | paso row tail =>
      apply FilasMarcadas.paso (interioresEstado k s) row
      rcases filaImplica pc hc row with ⟨t,st,ht,rfl⟩|⟨_,rfl⟩
      · exact ih (pcSiguiente pc st) ht tail
      · cases h with
        | zero => exact .fin _
        | succ h =>
          have h0 := fondoTerminal tail
          omega

theorem rectanguloMarcado {e p w h : Nat} (r : Rectangulo e p w h) :
    FilasMarcadas h (tope w e p) (List.replicate (40*w) 0) := by
  obtain ⟨hw,_,ue,up,hist⟩ := r
  cases w with
  | zero => omega
  | succ k =>
    apply marcaHistoria (s:=⟨0,H12.Aristas.inicial e p⟩) (by decide : 0<213) _ hist
    intro i hi
    simp only [H12.Aristas.inicial]
    split
    · exact ue
    · split
      · exact up
      · exact Nat.two_pow_pos _

#print axioms rectanguloMarcado
end H21.Fichas
