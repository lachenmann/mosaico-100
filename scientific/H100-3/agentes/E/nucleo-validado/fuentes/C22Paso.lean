import A21Paso
import C22Foco
namespace H22.Grande
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open H21.Fichas
open H100.Interprete
open H2.Banco40 (objetivo)
open H2.BitsE
theorem largoG (m k : Nat) (s : Estado) : (filaGrande m k s).length=(m+40)*(k+1) := by
  change ((5+2*s.pc+(H21.Fichas.bloque k (s.reg 0)).1.toNat)::(H2.FilaE.normales (H21.Fichas.bloque k (s.reg 0)).2 ++
    H2.FilaE.bandas (tramo k s.reg 1 (m+39)))).length=_
  rw [show (m+40)*(k+1)=(m+39)*(k+1)+(k+1) from Nat.succ_mul ..]
  simp [H2.FilaE.normales,H21.Fichas.bloque,largoBandas]; omega

private theorem cabePon {k : Nat} {b : Banco} (hb : Cabe k b) (i v : Nat) (hv : v<2^(k+1)) :
    Cabe k (pon b i v) := by
  intro j hj
  by_cases he : j=i <;> simp [pon,he,hv,hb j hj]

private theorem ponMismo (b : Banco) (i : Nat) : pon b i (b i)=b := by
  funext j
  by_cases h : j=i <;> simp [pon,h]

def ReglaG (m k _pc : Nat) (b : Banco) (ys : List Nat) : Option Instr → Prop
  | some (.inc i j) => ∃ v, v<2^(k+1) ∧ Efecto 0 (b i) v ∧ ys=filaGrande m k ⟨j,pon b i v⟩
  | some (.dec i z j) =>
      (∃ v, v<2^(k+1) ∧ Efecto 2 (b i) v ∧ ys=filaGrande m k ⟨z,pon b i v⟩) ∨
      (∃ v, v<2^(k+1) ∧ Efecto 1 (b i) v ∧ ys=filaGrande m k ⟨j,pon b i v⟩)
  | some (.salta j) => ys=filaGrande m k ⟨j,b⟩
  | some .acepta => ys=List.replicate ((m+40)*(k+1)) 0
  | _ => False

private theorem borraCompletaG {m k : Nat} {pc : Fin 213} (b : Banco) :
    (0 :: ((H2.Banco40.norte (focoG m k b (objetivo pc))).map (fun _ => 0))) =
      List.replicate ((m+40)*(k+1)) 0 := by
  let a := focoG m k b (objetivo pc)
  have hh : filaGrande m k ⟨pc,b⟩ =
      (5+2*pc.val+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a := by
    rw [filaGrande,←bancoFocoG m k b (objetivo pc) (H2.Banco40.acotado pc)]; rfl
  have all := congrArg (List.map (fun _ : Nat => 0)) hh.symm
  simpa only [List.map_cons,List.map_const',largoG] using all

theorem reglaFilaG (m k : Nat) (pc : Fin 213) (b : Banco) (hb : Cabe k b) (ys : List Nat) :
    Fila (filaGrande m k ⟨pc,b⟩) ys ↔ ReglaG m k pc b ys (programa pc) := by
  let r := objetivo pc
  let a := focoG m k b r
  have hr : r<40 := H2.Banco40.acotado pc
  have ha : H2.Banco40.banco a=tramo k b 0 (m+40) := bancoFocoG m k b r hr
  have largo : (H2.Banco40.banco a).length=m+40 := by rw [ha,longitudTramo]
  have imp (j : Nat) : filaGrande m k ⟨j,b⟩ =
      (5+2*j+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a := by
    rw [filaGrande,←ha]; rfl
  rw [imp]
  unfold Fila
  have nonv : H2.Banco40.norte a≠[] := by
    intro z
    have len := congrArg List.length (imp pc.val)
    rw [largoG,z] at len
    have lg : 40≤(m+40)*(k+1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right (m+40) (by omega))
    simp at len; omega
  rw [H22.Banco.filaVariable pc a (regFocoG _ _ _ _) nonv ys]
  unfold H2.Banco40.siguiente
  cases hp : programa pc with
  | none => rfl
  | some op =>
    cases op with
    | inc i j =>
      have hi : r=i := by simp [r,objetivo,hp]
      simpa only [ReglaG,←hi] using actualizaFocoG m k b r hr (hb r hr) 0 j ys
    | dec i z j =>
      have hi : r=i := by simp [r,objetivo,hp]
      simpa only [ReglaG,←hi] using or_congr
        (actualizaFocoG m k b r hr (hb r hr) 2 z ys) (actualizaFocoG m k b r hr (hb r hr) 1 j ys)
    | salta j => exact (congrArg (ys=·) (imp j).symm).to_iff
    | acepta => exact (congrArg (ys=·) (borraCompletaG (m:=m) (k:=k) (pc:=pc) b)).to_iff
    | rechaza => rfl

private theorem aceptaUnica (pc : Fin 213) : programa pc=some .acepta → pc.val=211 := by
  decide +revert

private theorem pcSiguienteG {s t : Estado} (hr : s.pc<213) (st : Paso s t) : t.pc<213 := by
  obtain ⟨j,hj,h⟩ := (H12.Aristas.pasoLiteral _ _ hr).mp st
  rw [←h.2.1]; exact H12.Aristas.limiteDestino hj

theorem filaImplicaG {m k : Nat} {s : Estado} {ys : List Nat} (hpc : s.pc<213) (hc : Cabe k s.reg)
    (hf : Fila (filaGrande m k s) ys) :
    (∃ t, Paso s t ∧ Cabe k t.reg ∧ ys=filaGrande m k t) ∨
    (s.pc=211 ∧ ys=List.replicate ((m+40)*(k+1)) 0) := by
  obtain ⟨pc,b⟩ := s
  have rg := (reglaFilaG m k ⟨pc,hpc⟩ b hc ys).mp hf
  change ReglaG m k pc b ys (programa pc) at rg
  cases h : programa pc with
  | none => rw [h] at rg; exact False.elim rg
  | some op =>
    rw [h] at rg
    cases op with
    | inc i j =>
      obtain ⟨v,hv,ef,eq⟩ := rg
      change v=b i+1 at ef
      subst v
      exact Or.inl ⟨_,.inc h,cabePon hc _ _ hv,eq⟩
    | dec i z j =>
      rcases rg with ⟨v,hv,ef,eq⟩|⟨v,hv,ef,eq⟩
      · change b i=0 ∧ v=b i at ef
        obtain ⟨hz,rfl⟩ := ef
        rw [ponMismo] at eq
        exact Or.inl ⟨_,.cero h hz,hc,eq⟩
      · change b i=v+1 at ef
        exact Or.inl ⟨_,.pos h ef,cabePon hc _ _ hv,eq⟩
    | salta j => exact Or.inl ⟨_,.salta h,hc,rg⟩
    | acepta => exact Or.inr ⟨aceptaUnica ⟨pc,hpc⟩ h,rg⟩
    | rechaza => exact False.elim rg


#print axioms filaImplicaG
end H22.Grande
