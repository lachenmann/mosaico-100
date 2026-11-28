import Clasifica104
import H2Banco40

namespace H22.Pistas.Filas
open H2.FichasE H22.Pistas.Campos H22.Pistas.Literal
set_option maxHeartbeats 10000000
set_option maxRecDepth 65536

def hAnt (h : Nat) := if h=124 then 0 else h
def vAnt (v : Nat) := if v=0 then 0 else v-2
def deshace (f : Ficha) : Ficha := ⟨hAnt f.oeste,hAnt f.este,vAnt f.norte,vAnt f.sur⟩

private theorem originales : H2.FichasE.literal.all (fun f => decide (deshace (levanta f)=f))=true := by decide
private theorem nuevas : (cabezas++arranque).all (fun f => decide (f.norte<3 ∨ 432<f.norte))=true := by decide

theorem hereda {f : Ficha} (hf : f∈tabla) (hn : 3≤f.norte ∧ f.norte≤432) :
    deshace f ∈ H2.FichasE.literal := by
  rcases (H22.Pistas.Literal.corresponde f).mp hf with ⟨t,hm,rfl⟩|c|a
  · have eq : deshace (levanta t)=t := of_decide_eq_true (List.all_eq_true.mp originales _ hm)
    rwa [eq]
  · have en : f∈cabezas++arranque := List.mem_append_left _ c
    have zz : f.norte<3 ∨ 432<f.norte := of_decide_eq_true (List.all_eq_true.mp nuevas _ en)
    omega
  · have en : f∈cabezas++arranque := List.mem_append_right _ a
    have zz : f.norte<3 ∨ 432<f.norte := of_decide_eq_true (List.all_eq_true.mp nuevas _ en)
    omega

inductive Barrido : Nat → List Nat → List Nat → Nat → Prop
  | borde (w) : Barrido w [] [] w
  | paso {w e n s ns ss fin} (hf : ⟨w,e,n,s⟩∈tabla) (h : Barrido e ns ss fin) :
      Barrido w (n::ns) (s::ss) fin

theorem filaAntigua {ini fin ns ss} (b : Barrido ini ns ss fin)
    (n : ∀ x∈ns, 3≤x ∧ x≤432) (f : hAnt fin=0) :
    H2.FilaE.Lee (fun t => t∈H2.FichasE.literal) (hAnt ini) (ns.map vAnt) (ss.map vAnt) := by
  induction b with
  | borde w =>
      simp only [List.map_nil,f]
      exact .borde
  | @paso w e n0 s ns ss fin hf _ ih =>
      have h := hereda hf (n n0 (by simp))
      exact .paso h (ih (fun x hx => n x (by simp [hx])) f)

theorem efectoHistorico (pc : Fin 213) (a : H2.Banco40.Banco) (h : (H2.Banco40.banco a).length=40)
    (r : H2.Banco40.reg a=H2.Banco40.objetivo pc) {ns ss fin}
    (b : Barrido 124 ns ss fin) (n : ∀ x∈ns, 3≤x ∧ x≤432) (f : hAnt fin=0)
    (z : ns.map vAnt=(5+2*pc.val+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a) :
    H2.Banco40.siguiente pc a (ss.map vAnt) := by
  have bb := filaAntigua b n f
  rw [z] at bb
  exact (H2.Banco40.fila40 pc a h r _).mp bb

def hNuevo (h : Nat) := if h=0 then 124 else h
def vNuevo (n : Nat) := if n=0 then 0 else n+2

theorem extiendeNormal {w ns ss} (h : H2.FilaE.Lee (fun t => t∈H2.FichasE.literal) w ns ss)
    (norm : ∀ v∈ss, 0<v) : Barrido (hNuevo w) (ns.map vNuevo) (ss.map vNuevo) 124 := by
  induction h with
  | borde => exact Barrido.borde 124
  | @paso w e n s ns ss hmem _ ih =>
      have hs := norm s (by simp)
      have t := (H22.Pistas.Literal.corresponde (levanta ⟨w,e,n,s⟩)).mpr
        (Or.inl ⟨_,hmem,rfl⟩)
      apply Barrido.paso (e:=hNuevo e)
      · simpa [hNuevo,vNuevo,levanta,Nat.ne_of_gt hs] using t
      · exact ih (fun v hv => norm v (by simp [hv]))

#print axioms hereda
#print axioms efectoHistorico
#print axioms extiendeNormal
end H22.Pistas.Filas
