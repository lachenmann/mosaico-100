import MaquinaTransporte

namespace H12.Maquina
open H100.Interprete H11.Fuente

theorem limpia151 (s : Registros) (y : Nat) : R 151 {s with r34:=y} 152 {s with r34:=0} := by
  induction y with
  | zero => avanzaZ fila151; exact .id _
  | succ y ih => avanzaP fila151 con y; exact ih

theorem compararDentro (s : Registros) (f n : Nat) (h : f<n) :
    R 148 {s with r33:=f,r34:=n} 152 {s with r33:=0,r34:=0} := by
  induction f generalizing n with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    avanzaZ fila148
    avanzaP fila150 con n
    exact limpia151 {s with r33:=0} n
  | succ f ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    avanzaP fila148 con f
    avanzaP fila149 con n
    exact ih n (by omega)

theorem compararFuera (s : Registros) (f n : Nat) (h : n≤f) :
    ∃ t, R 148 {s with r33:=f,r34:=n} 212 t := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    refine ⟨{s with r33:=0,r34:=0},?_⟩
    avanzaZ fila148
    avanzaZ fila150
    exact .id _
  | succ f ih =>
    cases n with
    | zero =>
      refine ⟨{s with r33:=f,r34:=0},?_⟩
      avanzaP fila148 con f
      avanzaZ fila149
      exact .id _
    | succ n =>
      obtain ⟨t,ht⟩ := ih n (by omega)
      refine ⟨t,?_⟩
      avanzaP fila148 con f
      avanzaP fila149 con n
      exact ht

/-- La subrutina 138 conserva los dos argumentos y devuelve los temporales a cero en éxito. -/
theorem validaDentro (s : Registros) (f n : Nat) (h : f<n) :
    R 138 {s with r8:=f,r9:=n,r12:=0,r33:=0,r34:=0} 152
          {s with r8:=f,r9:=n,r12:=0,r33:=0,r34:=0} := by
  apply (copia138 {s with r9:=n,r34:=0} f 0 0).trans
  simp only [Nat.zero_add]
  apply (copia143 {s with r8:=f,r33:=f} n 0 0).trans
  simp only [Nat.zero_add]
  exact compararDentro {s with r8:=f,r9:=n,r12:=0} f n h

theorem validaFuera (s : Registros) (f n : Nat) (h : n≤f) :
    ∃ t, R 138 {s with r8:=f,r9:=n,r12:=0,r33:=0,r34:=0} 212 t := by
  obtain ⟨t,ht⟩ := compararFuera {s with r8:=f,r9:=n,r12:=0} f n h
  refine ⟨t,?_⟩
  apply (copia138 {s with r9:=n,r34:=0} f 0 0).trans
  simp only [Nat.zero_add]
  apply (copia143 {s with r8:=f,r33:=f} n 0 0).trans
  simp only [Nat.zero_add]
  exact ht

#print axioms validaDentro
#print axioms validaFuera
end H12.Maquina
