import D22Entrada
namespace H22.Palabra115
open H11.Bloques H21.Fichas H21.Entrada H11.Balance H11.REGDigitos
theorem rectPos {e p : Nat} (he : 0<e) (hp : 0<p) (em : H11.Fuente.Emite e p) :
    ∃ k l, 0<l ∧ e<2^k ∧ p<2^k ∧ Rectangulo e p (k+1) (l+1) := by
  obtain ⟨b,cam⟩ := (enlaceI e p he hp).mp em
  obtain ⟨n,cn⟩ := H12.ComposicionPasos.conLongitud cam
  have hn : 0<n := by
    cases n with
    | zero => cases cn
    | succ k => omega
  obtain ⟨u,hu⟩ := historiaConstruye cn (by decide : 0<213) rfl
  obtain ⟨cab,_⟩ := hu u (Nat.le_refl _)
  obtain ⟨cab2,fil⟩ := hu (u+1) (Nat.le_succ _)
  exact ⟨u+1,n,hn,cab 0 (by decide),cab 1 (by decide),Nat.zero_lt_succ _,
    Nat.zero_lt_succ _,cab2 0 (by decide),cab2 1 (by decide),fil⟩

end H22.Palabra115
