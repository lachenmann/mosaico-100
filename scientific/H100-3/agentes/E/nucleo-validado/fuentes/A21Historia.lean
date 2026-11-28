import A21Paso
import MaquinaSimulacion

namespace H21.Fichas
open H100.Interprete
open H12.ComposicionPasos (Pasos)

theorem filaNoEmpiezaCero (xs ys : List Nat) : ¬Fila (0::xs) ys := by
  intro row
  cases row with
  | paso tile tail =>
    have h := (H2.FilaE.fichaGlobal _).mp tile
    rcases h with ⟨k,_,_,hn,_⟩|⟨_,_,hn,_⟩
    · change 0=5+k at hn; omega
    · exact (Nat.lt_irrefl 0) hn

private theorem fondoCons (k : Nat) : ∃ xs, List.replicate (40*(k+1)) 0=0::xs := by
  have h : 40*(k+1)=40*(k+1)-1+1 := by omega
  rw [h,List.replicate_succ]; exact ⟨_,rfl⟩

private theorem filaDistinta (k : Nat) (s : Estado) :
    filaEstado k s≠List.replicate (40*(k+1)) 0 := by
  obtain ⟨x,xs,h,hp⟩ := cabPositiva k s
  obtain ⟨ys,e⟩ := fondoCons k
  rw [h,e]
  simp [show x≠0 by omega]

theorem fondoTerminal {k n : Nat} {ys : List Nat}
    (hs : Filas n (List.replicate (40*(k+1)) 0) ys) : n=0 := by
  obtain ⟨xs,e⟩ := fondoCons k
  rw [e] at hs
  cases hs with
  | fin => rfl
  | paso row _ => exact False.elim (filaNoEmpiezaCero _ _ row)

theorem historiaExtrae {k h : Nat} {s : Estado} (pc : s.pc<213) (hc : Cabe k s.reg)
    (hs : Filas h (filaEstado k s) (List.replicate (40*(k+1)) 0)) :
    ∃ n b, h=n+1 ∧ Pasos n s ⟨211,b⟩ := by
  induction h generalizing s with
  | zero =>
    have ident {u v : List Nat} (d : Filas 0 u v) : u=v := by cases d; rfl
    exact False.elim (filaDistinta k s (ident hs))
  | succ h ih =>
    cases hs with
    | paso row tail =>
      rcases filaImplica pc hc row with ⟨t,st,ht,rfl⟩|⟨p,rfl⟩
      · obtain ⟨n,b,len,cam⟩ := ih (pcSiguiente pc st) ht tail
        exact ⟨n+1,b,by omega,.mas st cam⟩
      · have h0 := fondoTerminal tail
        obtain ⟨p',b⟩ := s
        change p'=211 at p
        subst p'
        exact ⟨0,b,by omega,.cero _⟩

private theorem limiteFinito (b : Banco) (n : Nat) : ∃ u, ∀ i<n, b i≤u := by
  induction n with
  | zero => exact ⟨0,by omega⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨max u (b n),?_⟩
    intro i hi
    by_cases he : i=n
    · subst i; omega
    · have := h i (by omega); omega

theorem cabeFinalmente (b : Banco) : ∃ u, ∀ k≥u, Cabe k b := by
  obtain ⟨u,h⟩ := limiteFinito b 40
  refine ⟨u,?_⟩
  intro k hk i hi
  have := h i hi
  have ht : k+1<2^(k+1) := Nat.lt_two_pow_self
  omega

theorem historiaConstruye {s t : Estado} {n : Nat} (cam : Pasos n s t) (pc : s.pc<213)
    (acepta : t.pc=211) : ∃ u, ∀ k≥u, Cabe k s.reg ∧
    Filas (n+1) (filaEstado k s) (List.replicate (40*(k+1)) 0) := by
  induction cam with
  | cero s =>
    obtain ⟨i,b⟩ := s
    change i=211 at acepta; subst i
    obtain ⟨u,hu⟩ := cabeFinalmente b
    exact ⟨u,fun k hk => ⟨hu k hk,.paso (filaDeAceptacion k b (hu k hk)) (.fin _)⟩⟩
  | @mas n s m t st _ ih =>
    obtain ⟨u,hu⟩ := ih (pcSiguiente pc st) acepta
    obtain ⟨v,hv⟩ := cabeFinalmente s.reg
    refine ⟨max u v,?_⟩
    intro k hk
    obtain ⟨hm,tail⟩ := hu k (by omega)
    have hs := hv k (by omega)
    exact ⟨hs,.paso (filaDePaso pc hs hm st) tail⟩

private theorem olvidaLongitud {n : Nat} {s t : Estado} (p : Pasos n s t) : Llega s t := by
  induction p with
  | cero => exact .id _
  | mas paso _ ih => exact .mas paso ih

theorem acepta_iff_rectangulo (e p : Nat) :
    (∃ b, Llega ⟨0,H12.Aristas.inicial e p⟩ ⟨211,b⟩) ↔ ∃ w h, Rectangulo e p w h := by
  constructor
  · rintro ⟨b,cam⟩
    obtain ⟨n,cn⟩ := H12.ComposicionPasos.conLongitud cam
    obtain ⟨u,hu⟩ := historiaConstruye cn (by decide : 0<213) rfl
    obtain ⟨hb,hs⟩ := hu u (Nat.le_refl _)
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    exact ⟨u+1,n+1,Nat.zero_lt_succ _,Nat.zero_lt_succ _,h0,h1,hs⟩
  · rintro ⟨w,h,hw,_,eFit,pFit,hs⟩
    cases w with
    | zero => omega
    | succ k =>
      have hb : Cabe k (H12.Aristas.inicial e p) := by
        intro i _
        simp only [H12.Aristas.inicial]
        split
        · exact eFit
        · split
          · exact pFit
          · exact Nat.two_pow_pos _
      obtain ⟨n,b,_,cam⟩ := historiaExtrae (s:=⟨0,H12.Aristas.inicial e p⟩) (by decide : 0<213) hb hs
      exact ⟨b,olvidaLongitud cam⟩

theorem enlaceI (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ ∃ b, Llega ⟨0,H12.Aristas.inicial e p⟩ ⟨211,b⟩ := by
  simpa only [H12.bancosIniciales] using H12.Maquina.emite_iff_acepta e p he hp

theorem emite_iff_rectangulo (e p : Nat) (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ ∃ w h, Rectangulo e p w h :=
  (enlaceI e p he hp).trans (acepta_iff_rectangulo e p)

#print axioms enlaceI
#print axioms acepta_iff_rectangulo
#print axioms historiaExtrae
#print axioms historiaConstruye
#print axioms emite_iff_rectangulo
end H21.Fichas
