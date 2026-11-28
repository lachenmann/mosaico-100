import A21Base

namespace H21.Fichas
open H100.Interprete (pon)
open H2.FilaE (Bloque bandas normales marcado)
open H2.Banco40 (reg banco cabeza cola norte actualiza operacion)
open H2.Operacion (cabBits otroBits)
open H2.BitsE

def foco (k : Nat) (b : H100.Interprete.Banco) : Nat → H2.Banco40.Banco
  | 0 => .inicial (bloque k (b 0)) (tramo k b 1 39)
  | j+1 => .posterior (bloque k (b 0)) (tramo k b 1 j) (bloque k (b (j+1)))
       (tramo k b (j+2) (38-j))

@[simp] theorem regFoco (k b r) : reg (foco k b r)=r := by
  cases r <;> simp [foco,reg]

theorem bancoFoco (k b r) (hr : r<40) : banco (foco k b r)=tramo k b 0 40 := by
  cases r with
  | zero => rfl
  | succ j =>
    change _ :: (tramo k b 1 j ++ bloque k (b (j+1)) :: tramo k b (j+2) (38-j)) =
      _ :: tramo k b 1 39
    congr 1
    have h := concatenaTramo k b 1 j (38-j+1)
    rw [show j+(38-j+1)=39 by omega] at h
    simpa only [tramo,Nat.add_comm 1 j] using h.symm

def reemplaza (a : H2.Banco40.Banco) (t : Bloque) : H2.Banco40.Banco :=
  match a with
  | .inicial _ post => .inicial t post
  | .posterior x pre _ post => .posterior x pre t post

def elegido : H2.Banco40.Banco → Bloque
  | .inicial x _ => x
  | .posterior _ _ t _ => t

@[simp] theorem elegidoFoco (k b r) : elegido (foco k b r)=bloque k (b r) := by cases r <;> rfl

theorem focoPon (k b r v) :
    foco k (pon b r v) r=reemplaza (foco k b r) (bloque k v) := by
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

theorem muestra (j : Nat) (a : H2.Banco40.Banco) :
    colores j (banco a)=(5+2*j+(cabeza a).1.toNat)::norte a := rfl

def bits (t : Bloque) := t.1 :: t.2

theorem reemplazo (m : Fin 3) (dst : Nat) (a : H2.Banco40.Banco) (ys : List Nat) :
    actualiza m dst a=some ys ↔ ∃ t : Bloque,
    operacion m (bits (elegido a))=some (bits t) ∧
      ys=colores dst (banco (reemplaza a t)) := by
  have largo (bs : List Bool) (ht : operacion m (bits (elegido a))=some bs) :
      (bits (elegido a)).length=bs.length := by
    unfold operacion at ht
    split at ht
    · exact (sube_iff _ _).mp ht |>.1
    · split at ht
      · exact (baja_iff _ _).mp ht |>.1
      · split at ht <;> simp_all
  cases a with
  | inicial x post =>
    simp only [actualiza,elegido,reemplaza,banco,cabeza,cola]
    constructor
    · intro h
      obtain ⟨bs,op,eq⟩ := Option.map_eq_some_iff.mp h
      cases bs with
      | nil => simpa [bits] using largo [] op
      | cons b bs => exact ⟨⟨b,bs⟩,op,by simpa [colores,cabBits,List.cons_append] using eq.symm⟩
    · rintro ⟨⟨b,bs⟩,op,rfl⟩
      simpa [bits,cabBits,colores] using congrArg (Option.map (fun zs => cabBits dst zs ++ bandas post)) op
  | posterior x pre u post =>
    simp only [actualiza,elegido,reemplaza,banco,cabeza,cola]
    constructor
    · intro h
      obtain ⟨bs,op,eq⟩ := Option.map_eq_some_iff.mp h
      cases bs with
      | nil => simpa [bits] using largo [] op
      | cons b bs =>
        refine ⟨⟨b,bs⟩,op,?_⟩
        simpa [colores,cabBits,otroBits,bandas,marcado,List.append_assoc] using eq.symm
    · rintro ⟨⟨b,bs⟩,op,rfl⟩
      simpa [bits,cabBits,otroBits,colores,bandas,marcado,List.append_assoc] using
        congrArg (Option.map (fun zs => cabBits dst (x.1::x.2) ++ bandas pre ++ otroBits zs ++ bandas post)) op

def Efecto (m : Fin 3) (n v : Nat) : Prop :=
  if m=0 then v=n+1 else if m=1 then n=v+1 else n=0 ∧ v=n

theorem operacionIff (m : Fin 3) (xs ys : List Bool) :
    operacion m xs=some ys ↔ xs.length=ys.length ∧ Efecto m (numero xs) (numero ys) := by
  unfold operacion Efecto
  split
  · exact sube_iff _ _
  · split
    · exact baja_iff _ _
    · simp only [ceros_iff]
      by_cases h : numero xs=0
      · simp only [h,ite_true,Option.some.injEq,true_and]
        rw [igualdad]; omega
      · simp [h]

theorem actualizaFoco (k : Nat) (b : H100.Interprete.Banco) (r : Nat) (hr : r<40)
    (hb : b r<2^(k+1)) (m : Fin 3) (dst : Nat) (ys : List Nat) :
    actualiza m dst (foco k b r)=some ys ↔ ∃ v, v<2^(k+1) ∧ Efecto m (b r) v ∧
    ys=filaEstado k ⟨dst,pon b r v⟩ := by
  rw [reemplazo]
  have orival : numero (bits (bloque k (b r)))=b r := valorPalabra _ _ hb
  constructor
  · rintro ⟨t,ho,rfl⟩
    rw [elegidoFoco,operacionIff,orival] at ho
    have hl : (bits t).length=k+1 := by simpa [bits,bloque] using ho.1.symm
    let v := numero (bits t)
    have hv : v<2^(k+1) := by simpa [v,hl] using cota (bits t)
    have tv : bits t=bits (bloque k v) := palabra_ext _ _ (by rw [hl]; simp [bits,bloque]) (valorPalabra _ v hv).symm
    have eq : t=bloque k v := by cases t; simpa [bits,Prod.ext_iff] using tv
    refine ⟨v,hv,ho.2,?_⟩
    rw [eq,←focoPon,bancoFoco _ _ _ hr]; rfl
  · rintro ⟨v,hv,ef,rfl⟩
    refine ⟨bloque k v,?_,?_⟩
    · rw [elegidoFoco,operacionIff,orival,show numero (bits (bloque k v))=v from valorPalabra _ _ hv]
      exact ⟨by simp [bits,bloque],ef⟩
    · rw [←focoPon,bancoFoco _ _ _ hr]; rfl

end H21.Fichas
