import A21Paso
namespace H22.Pistas.Anchos
open H100.Interprete (Banco Estado Instr programa Paso pon)
open H2.FilaE (Bloque bandas normales marcado)
open H2.Banco40 (reg banco cabeza cola norte actualiza operacion objetivo)
open H2.BitsE
open H21.Fichas (bloque colores Efecto elegido reemplaza bits operacionIff reemplazo valorPalabra Fila)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
def tramo (k : Nat → Nat) (b : Banco) : Nat → Nat → List Bloque
  | _,0 => []
  | i,t+1 => bloque (k i) (b i) :: tramo k b (i+1) t

@[simp] theorem longitudTramo (k : Nat → Nat) (b : Banco) (i t : Nat) :
    (tramo k b i t).length=t := by
  induction t generalizing i <;> simp_all [tramo]

theorem concatenaTramo (k : Nat → Nat) (b : Banco) (i n t : Nat) :
    tramo k b i (n+t)=tramo k b i n ++ tramo k b (i+n) t := by
  induction n generalizing i with
  | zero => simp [tramo]
  | succ n ih =>
    rw [Nat.succ_add]; simp only [tramo,List.cons_append,List.cons.injEq,true_and]
    rw [ih]; congr 2 <;> omega

theorem congrTramo (k : Nat → Nat) (b c : Banco) (i t : Nat)
    (h : ∀ j, i≤j → j<i+t → b j=c j) : tramo k b i t=tramo k c i t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [tramo,h i (by omega) (by omega),List.cons.injEq,true_and]
    exact ih (i+1) (fun j lo hi => h j (by omega) (by omega))

def filaEstado (k : Nat → Nat) (s : Estado) := colores s.pc (tramo k s.reg 0 40)
def foco (k : Nat → Nat) (b : H100.Interprete.Banco) : Nat → H2.Banco40.Banco
  | 0 => .inicial (bloque (k 0) (b 0)) (tramo k b 1 39)
  | j+1 => .posterior (bloque (k 0) (b 0)) (tramo k b 1 j) (bloque (k (j+1)) (b (j+1)))
       (tramo k b (j+2) (38-j))

@[simp] theorem regFoco (k b r) : reg (foco k b r)=r := by
  cases r <;> simp [foco,reg]

theorem bancoFoco (k b r) (hr : r<40) : banco (foco k b r)=tramo k b 0 40 := by
  cases r with
  | zero => rfl
  | succ j =>
    change _ :: (tramo k b 1 j ++ bloque (k (j+1)) (b (j+1)) :: tramo k b (j+2) (38-j)) =
      _ :: tramo k b 1 39
    congr 1
    have h := concatenaTramo k b 1 j (38-j+1)
    rw [show j+(38-j+1)=39 by omega] at h
    simpa only [tramo,Nat.add_comm 1 j] using h.symm

@[simp] theorem elegidoFoco (k b r) : elegido (foco k b r)=bloque (k r) (b r) := by cases r <;> rfl

theorem focoPon (k b r v) :
    foco k (pon b r v) r=reemplaza (foco k b r) (bloque (k r) v) := by
  have fuera (i t : Nat) (h : r<i ∨ i+t≤r) : tramo k (pon b r v) i t=tramo k b i t := by
    apply congrTramo
    intro j lo hi
    simp [pon,show j≠r by omega]
  cases r with
  | zero =>
    simp only [foco,reemplaza,pon,ite_true]
    congr 1

  | succ r =>
    simp only [foco,reemplaza]
    rw [fuera 1 r (Or.inr (by omega)),fuera (r+2) (38-r) (Or.inl (by omega))]
    simp [pon]

theorem actualizaFoco (k : Nat → Nat) (b : H100.Interprete.Banco) (r : Nat) (hr : r<40)
    (hb : b r<2^(k r+1)) (m : Fin 3) (dst : Nat) (ys : List Nat) :
    actualiza m dst (foco k b r)=some ys ↔ ∃ v, v<2^(k r+1) ∧ Efecto m (b r) v ∧
    ys=filaEstado k ⟨dst,pon b r v⟩ := by
  rw [reemplazo]
  have orival : numero (bits (bloque (k r) (b r)))=b r := valorPalabra _ _ hb
  constructor
  · rintro ⟨t,ho,rfl⟩
    rw [elegidoFoco,operacionIff,orival] at ho
    have hl : (bits t).length=k r+1 := by simpa [bits,bloque] using ho.1.symm
    let v := numero (bits t)
    have hv : v<2^(k r+1) := by simpa [v,hl] using cota (bits t)
    have tv : bits t=bits (bloque (k r) v) := palabra_ext _ _ (by rw [hl]; simp [bits,bloque]) (valorPalabra _ v hv).symm
    have eq : t=bloque (k r) v := by cases t; simpa [bits,Prod.ext_iff] using tv
    refine ⟨v,hv,ho.2,?_⟩
    rw [eq,←focoPon,bancoFoco _ _ _ hr]; rfl
  · rintro ⟨v,hv,ef,rfl⟩
    refine ⟨bloque (k r) v,?_,?_⟩
    · rw [elegidoFoco,operacionIff,orival,show numero (bits (bloque (k r) v))=v from valorPalabra _ _ hv]
      exact ⟨by simp [bits,bloque],ef⟩
    · rw [←focoPon,bancoFoco _ _ _ hr]; rfl

def Cabe (k : Nat → Nat) (b : Banco) := ∀ i, i<40 → b i<2^(k i+1)

private theorem cabePon {k : Nat → Nat} {b : Banco} (hb : Cabe k b) (i v : Nat) (hv : v<2^(k i+1)) :
    Cabe k (pon b i v) := by
  intro j hj
  by_cases he : j=i <;> simp [pon,he,hv,hb j hj]

private theorem ponMismo (b : Banco) (i : Nat) : pon b i (b i)=b := by
  funext j
  by_cases h : j=i <;> simp [pon,h]

def Regla (k : Nat → Nat) (_pc : Nat) (b : Banco) (ys : List Nat) : Option Instr → Prop
  | some (.inc i j) => ∃ v, v<2^(k i+1) ∧ Efecto 0 (b i) v ∧ ys=filaEstado k ⟨j,pon b i v⟩
  | some (.dec i z j) =>
      (∃ v, v<2^(k i+1) ∧ Efecto 2 (b i) v ∧ ys=filaEstado k ⟨z,pon b i v⟩) ∨
      (∃ v, v<2^(k i+1) ∧ Efecto 1 (b i) v ∧ ys=filaEstado k ⟨j,pon b i v⟩)
  | some (.salta j) => ys=filaEstado k ⟨j,b⟩
  | some .acepta => ys=List.replicate ((filaEstado k ⟨_pc,b⟩).length) 0
  | _ => False

private theorem borraCompleta {k : Nat → Nat} {pc : Fin 213} (b : Banco) :
    (0 :: ((H2.Banco40.norte (foco k b (objetivo pc))).map (fun _ => 0))) =
      List.replicate ((filaEstado k ⟨pc,b⟩).length) 0 := by
  let a := foco k b (objetivo pc)
  have hh : filaEstado k ⟨pc,b⟩ =
      (5+2*pc.val+(H2.Banco40.cabeza a).1.toNat)::H2.Banco40.norte a := by
    rw [filaEstado,←bancoFoco k b (objetivo pc) (H2.Banco40.acotado pc)]; rfl
  have all := congrArg (List.map (fun _ : Nat => 0)) hh.symm
  simpa only [List.map_cons,List.map_const'] using all

theorem reglaFila (k : Nat → Nat) (pc : Fin 213) (b : Banco) (hb : Cabe k b) (ys : List Nat) :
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

theorem filaImplica {k : Nat → Nat} {s : Estado} {ys : List Nat} (hpc : s.pc<213) (hc : Cabe k s.reg)
    (hf : Fila (filaEstado k s) ys) :
    (∃ t, Paso s t ∧ Cabe k t.reg ∧ ys=filaEstado k t) ∨
    (s.pc=211 ∧ ys=List.replicate ((filaEstado k s).length) 0) := by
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
    | acepta => exact Or.inr ⟨(show ∀ u : Fin 213, programa u=some .acepta → u.val=211 by decide) ⟨pc,hpc⟩ h,rg⟩
    | rechaza => exact False.elim rg

theorem filaDePaso {k : Nat → Nat} {s t : Estado} (hpc : s.pc<213) (hc : Cabe k s.reg)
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


#print axioms filaImplica
#print axioms filaDePaso
end H22.Pistas.Anchos
