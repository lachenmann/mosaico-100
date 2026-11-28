import A21Foco

namespace H21.Fichas
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open H100.Interprete
open H2.Banco40 (objetivo)
open H2.BitsE

def Cabe (k : Nat) (b : Banco) := ∀ i, i<40 → b i<2^(k+1)

private theorem cabePon {k : Nat} {b : Banco} (hb : Cabe k b) (i v : Nat) (hv : v<2^(k+1)) :
    Cabe k (pon b i v) := by
  intro j hj
  by_cases he : j=i <;> simp [pon,he,hv,hb j hj]

private theorem ponMismo (b : Banco) (i : Nat) : pon b i (b i)=b := by
  funext j
  by_cases h : j=i <;> simp [pon,h]

def Regla (k _pc : Nat) (b : Banco) (ys : List Nat) : Option Instr → Prop
  | some (.inc i j) => ∃ v, v<2^(k+1) ∧ Efecto 0 (b i) v ∧ ys=filaEstado k ⟨j,pon b i v⟩
  | some (.dec i z j) =>
      (∃ v, v<2^(k+1) ∧ Efecto 2 (b i) v ∧ ys=filaEstado k ⟨z,pon b i v⟩) ∨
      (∃ v, v<2^(k+1) ∧ Efecto 1 (b i) v ∧ ys=filaEstado k ⟨j,pon b i v⟩)
  | some (.salta j) => ys=filaEstado k ⟨j,b⟩
  | some .acepta => ys=List.replicate (40*(k+1)) 0
  | _ => False

private theorem borraCompleta {k : Nat} {pc : Fin 213} (b : Banco) :
    (0 :: ((H2.Banco40.norte (foco k b (objetivo pc))).map (fun _ => 0))) =
      List.replicate (40*(k+1)) 0 := by
  let a := foco k b (objetivo pc)
  have hh : filaEstado k ⟨pc,b⟩ =
      (5+2*pc.val+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a := by
    rw [filaEstado,←bancoFoco k b (objetivo pc) (H2.Banco40.acotado pc)]; rfl
  have all := congrArg (List.map (fun _ : Nat => 0)) hh.symm
  simpa only [List.map_cons,List.map_const',largoFila] using all

theorem reglaFila (k : Nat) (pc : Fin 213) (b : Banco) (hb : Cabe k b) (ys : List Nat) :
    Fila (filaEstado k ⟨pc,b⟩) ys ↔ Regla k pc b ys (programa pc) := by
  let r := objetivo pc
  let a := foco k b r
  have hr : r<40 := H2.Banco40.acotado pc
  have ha : H2.Banco40.banco a=tramo k b 0 40 := bancoFoco k b r hr
  have largo : (H2.Banco40.banco a).length=40 := by rw [ha,longitudTramo]
  have imp (j : Nat) : filaEstado k ⟨j,b⟩ =
      (5+2*j+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a := by
    rw [filaEstado,←ha]; rfl
  rw [imp]
  unfold Fila
  rw [H2.Banco40.fila40 pc a largo (regFoco _ _ _) ys]
  unfold H2.Banco40.siguiente
  cases hp : programa pc with
  | none => rfl
  | some op =>
    cases op with
    | inc i j =>
      have hi : r=i := by simp [r,objetivo,hp]
      simpa only [Regla,←hi] using actualizaFoco k b r hr (hb r hr) 0 j ys
    | dec i z j =>
      have hi : r=i := by simp [r,objetivo,hp]
      simpa only [Regla,←hi] using or_congr
        (actualizaFoco k b r hr (hb r hr) 2 z ys) (actualizaFoco k b r hr (hb r hr) 1 j ys)
    | salta j => exact (congrArg (ys=·) (imp j).symm).to_iff
    | acepta => exact (congrArg (ys=·) (borraCompleta (k:=k) (pc:=pc) b)).to_iff
    | rechaza => rfl

private theorem aceptaUnica (pc : Fin 213) : programa pc=some .acepta → pc.val=211 := by
  decide +revert

theorem pcSiguiente {s t : Estado} (hr : s.pc<213) (st : Paso s t) : t.pc<213 := by
  obtain ⟨j,hj,h⟩ := (H12.Aristas.pasoLiteral _ _ hr).mp st
  rw [←h.2.1]; exact H12.Aristas.limiteDestino hj

theorem filaImplica {k : Nat} {s : Estado} {ys : List Nat} (hpc : s.pc<213) (hc : Cabe k s.reg)
    (hf : Fila (filaEstado k s) ys) :
    (∃ t, Paso s t ∧ Cabe k t.reg ∧ ys=filaEstado k t) ∨
    (s.pc=211 ∧ ys=List.replicate (40*(k+1)) 0) := by
  obtain ⟨pc,b⟩ := s
  have rg := (reglaFila k ⟨pc,hpc⟩ b hc ys).mp hf
  change Regla k pc b ys (programa pc) at rg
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

theorem filaDePaso {k : Nat} {s t : Estado} (hpc : s.pc<213) (hc : Cabe k s.reg)
    (ht : Cabe k t.reg) (st : Paso s t) : Fila (filaEstado k s) (filaEstado k t) := by
  obtain ⟨pc,b⟩ := s
  apply (reglaFila k ⟨pc,hpc⟩ b hc _).mpr
  change Regla k pc b _ (programa pc)
  cases st with
  | @inc _ _ i j h =>
    rw [h]
    have hi : i<40 := by simpa [objetivo,h] using H2.Banco40.acotado ⟨pc,hpc⟩
    exact ⟨_,by simpa [pon] using ht i hi,rfl,rfl⟩
  | @cero _ _ i z j h hz =>
    rw [h]
    have hi : i<40 := by simpa [objetivo,h] using H2.Banco40.acotado ⟨pc,hpc⟩
    exact Or.inl ⟨b i,hc i hi,⟨hz,rfl⟩,by rw [ponMismo]⟩
  | @pos _ _ i z j v h hv =>
    rw [h]
    have hi : i<40 := by simpa [objetivo,h] using H2.Banco40.acotado ⟨pc,hpc⟩
    exact Or.inr ⟨v,by simpa [pon] using ht i hi,hv,rfl⟩
  | salta h => rw [h]; rfl

theorem filaDeAceptacion (k : Nat) (b : Banco) (hc : Cabe k b) :
    Fila (filaEstado k ⟨211,b⟩) (List.replicate (40*(k+1)) 0) := by
  apply (reglaFila k ⟨211,by decide⟩ b hc _).mpr
  rfl

end H21.Fichas
