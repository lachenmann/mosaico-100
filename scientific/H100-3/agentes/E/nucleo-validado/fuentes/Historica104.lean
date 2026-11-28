import Rectangulo104
import A21Historia

namespace H22.Pistas.Rectangulo
open H22.Pistas.Filas H22.Pistas.Literal H2.FichasE H2.FilaE H100.Interprete H21.Fichas
open H12.ComposicionPasos (Pasos)
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

private theorem oesteInterior : literal.all (fun f => decide (f.norte≤4 → 0<f.oeste))=true := by decide

private theorem entradaPos {w n ns ss} (l : Lee (fun f => f∈literal) w (n::ns) ss) (hn : n≤4) :
    0<w := by
  cases l with
  | paso hf _ => exact (of_decide_eq_true (List.all_eq_true.mp oesteInterior _ hf) : _≤4 → 0<w) hn

private theorem borra {w ns ss} (l : Lee (fun f => f∈literal) w ns ss)
    (ne : ns≠[]) (norte : ∀ n∈ns.tail,n≤4) (sur : ∀ s∈ss,s=0) :
    Barrido (hNuevo w) (ns.map vNuevo) (ss.map vNuevo) 0 := by
  induction l with
  | borde => exact False.elim (ne rfl)
  | @paso w e n s ns ss hmem tl ih =>
    have s0 := sur s (by simp)
    have tile := (Literal.corresponde (levanta ⟨w,e,n,s⟩)).mpr (Or.inl ⟨_,hmem,rfl⟩)
    have mt : (⟨hNuevo w,e,vNuevo n,vNuevo s⟩ : Ficha) ∈ H22.Pistas.Campos.tabla := by
      simpa [hNuevo,vNuevo,levanta,s0] using tile
    apply Barrido.paso mt
    cases ns with
    | nil => cases tl; exact .borde _
    | cons x xs =>
      have ep := entradaPos tl (norte x (by simp))
      have follow := ih (by simp) (fun a ha => norte a (List.mem_cons_of_mem x ha)) (fun a ha => sur a (by simp [ha]))
      simpa [hNuevo,Nat.ne_of_gt ep] using follow

private theorem bajos (k : Nat) (s : H100.Interprete.Estado) : ∀ x∈(filaEstado k s).tail, 0<x ∧ x≤4 := by
  intro x hx
  change x ∈ normales (H21.Fichas.bloque k (s.reg 0)).2 ++ bandas (tramo k s.reg 1 39) at hx
  rcases List.mem_append.mp hx with h|h
  · exact H2.Escaner.norteNormal _ _ h
  · exact H2.Escaner.norteBanda _ _ h

private theorem positivos (k : Nat) (s : H100.Interprete.Estado) : ∀ x∈filaEstado k s,0<x := by
  intro x hx
  change x ∈ (5+2*s.pc+(H21.Fichas.bloque k (s.reg 0)).1.toNat)::(filaEstado k s).tail at hx
  rcases List.mem_cons.mp hx with eq|mem
  · omega
  · exact (bajos k s x mem).1

private theorem camina {s t : H100.Interprete.Estado} {n : Nat} (cam : Pasos n s t) (pc : s.pc<213) (fin : t.pc=211) :
    ∃ u : Nat, ∀ k≥u, Cabe k s.reg ∧
      Filas (40*(k+1)) 124 ((filaEstado k s).map vNuevo) (n+1) := by
  induction cam with
  | cero s =>
    obtain ⟨i,b⟩ := s
    change i=211 at fin; subst i
    obtain ⟨u,cu⟩ := cabeFinalmente b
    refine ⟨u,fun k hk => ⟨cu k hk,.ultima (by simp [largoFila]) ?_⟩⟩
    have row := filaDeAceptacion k b (cu k hk)
    have nz : filaEstado k ⟨211,b⟩≠[] := by intro z; have h := largoFila k ⟨211,b⟩; rw [z] at h; simp at h
    have nuevo := borra row nz (fun x hx => (bajos k _ x hx).2)
      (fun x hx => List.eq_of_mem_replicate hx)
    simpa [vNuevo,hNuevo] using nuevo
  | @mas n s m t st _ ih =>
    obtain ⟨u,hu⟩ := ih (pcSiguiente pc st) fin
    obtain ⟨v,hv⟩ := cabeFinalmente s.reg
    refine ⟨max u v,?_⟩
    intro k hk
    obtain ⟨hm,tail⟩ := hu k (by omega)
    have hs := hv k (by omega)
    exact ⟨hs,.paso (by simp [largoFila])
      (extiendeNormal (filaDePaso pc hs hm st) (positivos k m)) tail⟩

theorem desdeEmision {e p : Nat} (he : 0<e) (hp : 0<p) (em : H11.Fuente.Emite e p) :
    ∃ u : Nat, ∀ k≥u, ∃ h, Filas (40*(k+1)) 124 ((filaEstado k ⟨0,H12.Aristas.inicial e p⟩).map vNuevo) h := by
  obtain ⟨b,llega⟩ := (enlaceI e p he hp).mp em
  obtain ⟨n,cam⟩ := H12.ComposicionPasos.conLongitud llega
  obtain ⟨u,hu⟩ := camina cam (by decide : 0<213) rfl
  exact ⟨u,fun k hk => ⟨n+1,(hu k hk).2⟩⟩

#print axioms desdeEmision
end H22.Pistas.Rectangulo
