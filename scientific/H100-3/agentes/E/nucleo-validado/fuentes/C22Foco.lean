import A21Foco
import C22Banco
namespace H22.Grande
open H21.Fichas
open H100.Interprete (pon)
open H2.FilaE (Bloque bandas normales marcado)
open H2.Banco40 (reg banco cabeza cola norte actualiza operacion)
open H2.Operacion (cabBits otroBits)
open H2.BitsE
def filaGrande (m k : Nat) (s : H100.Interprete.Estado) := colores s.pc (tramo k s.reg 0 (m+40))
def focoG (m k : Nat) (b : H100.Interprete.Banco) : Nat → H2.Banco40.Banco
  | 0 => .inicial (bloque k (b 0)) (tramo k b 1 (m+39))
  | j+1 => .posterior (bloque k (b 0)) (tramo k b 1 j) (bloque k (b (j+1)))
       (tramo k b (j+2) (m+38-j))

@[simp] theorem regFocoG (m k b r) : reg (focoG m k b r)=r := by
  cases r <;> simp [focoG,reg]

theorem bancoFocoG (m k b r) (hr : r<40) : banco (focoG m k b r)=tramo k b 0 (m+40) := by
  cases r with
  | zero => rfl
  | succ j =>
    change _ :: (tramo k b 1 j ++ bloque k (b (j+1)) :: tramo k b (j+2) (m+38-j)) =
      _ :: tramo k b 1 (m+39)
    congr 1
    have h := concatenaTramo k b 1 j (m+38-j+1)
    rw [show j+(m+38-j+1)=m+39 by omega] at h
    simpa only [tramo,Nat.add_comm 1 j] using h.symm

@[simp] theorem elegidoFocoG (m k b r) : elegido (focoG m k b r)=bloque k (b r) := by cases r <;> rfl

theorem focoPonG (m k b r v) :
    focoG m k (pon b r v) r=reemplaza (focoG m k b r) (bloque k v) := by
  have fuera (i t : Nat) (h : r<i ∨ i+t≤r) : tramo k (pon b r v) i t=tramo k b i t := by
    apply congrTramo
    intro j lo hi
    simp [pon,show j≠r by omega]
  cases r with
  | zero =>
    simp only [focoG,reemplaza,pon,ite_true]
    congr 1
    exact fuera 1 (m+39) (.inl (by decide))

  | succ r =>
    simp only [focoG,reemplaza]
    rw [fuera 1 r (Or.inr (by omega)),fuera (r+2) (m+38-r) (Or.inl (by omega))]
    simp [pon]

theorem actualizaFocoG (tamanio k : Nat) (b : H100.Interprete.Banco) (r : Nat) (hr : r<40)
    (hb : b r<2^(k+1)) (m : Fin 3) (dst : Nat) (ys : List Nat) :
    actualiza m dst (focoG tamanio k b r)=some ys ↔ ∃ v, v<2^(k+1) ∧ Efecto m (b r) v ∧
    ys=filaGrande tamanio k ⟨dst,pon b r v⟩ := by
  rw [reemplazo]
  have orival : numero (bits (bloque k (b r)))=b r := valorPalabra _ _ hb
  constructor
  · rintro ⟨t,ho,rfl⟩
    rw [elegidoFocoG,operacionIff,orival] at ho
    have hl : (bits t).length=k+1 := by simpa [bits,bloque] using ho.1.symm
    let v := numero (bits t)
    have hv : v<2^(k+1) := by simpa [v,hl] using cota (bits t)
    have tv : bits t=bits (bloque k v) := palabra_ext _ _ (by rw [hl]; simp [bits,bloque]) (valorPalabra _ v hv).symm
    have eq : t=bloque k v := by cases t; simpa [bits,Prod.ext_iff] using tv
    refine ⟨v,hv,ho.2,?_⟩
    rw [eq,←focoPonG,bancoFocoG _ _ _ _ hr]; rfl
  · rintro ⟨v,hv,ef,rfl⟩
    refine ⟨bloque k v,?_,?_⟩
    · rw [elegidoFocoG,operacionIff,orival,show numero (bits (bloque k v))=v from valorPalabra _ _ hv]
      exact ⟨by simp [bits,bloque],ef⟩
    · rw [←focoPonG,bancoFocoG _ _ _ _ hr]; rfl


end H22.Grande
