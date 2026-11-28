import Inicio104
import Operacion104

namespace H22.Pistas.Inicio
open H11.Balance H2.BitsE H2.FilaE H2.Operacion H21.Fichas H22.Pistas.Filas
open H2.FichasE (Ficha)

def bancoIni (d : Nat) : H100.Interprete.Banco := fun i => if i=0 then d else 0

private theorem recupera (x : Bloque) : bloque x.2.length (numero (x.1::x.2))=x := by
  let v := numero (x.1::x.2)
  have lim : v<2^(x.2.length+1) := cota (x.1::x.2)
  have eq := palabra_ext (palabra (x.2.length+1) v) (x.1::x.2) (by simp) (valorPalabra _ v lim)
  cases x with
  | mk a l =>
    change _=_ at eq
    simpa only [Prod.mk.injEq,bloque,palabra,List.cons.injEq] using eq

private theorem decodifica (xs : List Bloque) (k : Nat → Nat) (b : H100.Interprete.Banco) (i : Nat)
    (h : ∀ j, j<xs.length → bloque (k (i+j)) (b (i+j))=xs[j]?.getD (false,[])) :
    Anchos.tramo k b i xs.length=xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    change bloque (k i) (b i)::Anchos.tramo k b (i+1) xs.length=x::xs
    congr 1
    · simpa using h 0 (by simp)
    · apply ih
      intro j hj
      simpa [show i+1+j=i+(j+1) by omega] using h (j+1) (by simpa using hj)

theorem desdeBarrido {ns ss : List Nat} {d : Nat} (bar : Barrido 0 ns ss 124)
    (bits : ∀ n∈ns,n≤1) (dato : packLista 2 ns=d) :
    ∃ k : Nat → Nat, Anchos.Cabe k (bancoIni d) ∧ ss=Operacion.fila k 213 (bancoIni d) := by
  obtain ⟨x,os,lo,ve',vz,col⟩ := bancoInicial bar bits
  have ve := ve'.trans dato
  let xs := x::os
  let cel : Nat → Bloque := fun i => xs[i]?.getD (false,[])
  let k := fun i => (cel i).2.length
  have ln : xs.length=40 := by simp [xs,lo]
  have vals (i : Nat) (hi : i<40) : numero ((cel i).1::(cel i).2)=bancoIni d i := by
    cases i with
    | zero => simpa [xs,cel,bancoIni] using ve
    | succ i =>
      have ho : i<os.length := by omega
      simpa [cel,xs,List.getElem?_eq_getElem ho,bancoIni] using vz os[i] (List.getElem_mem ..)
  have cab : Anchos.Cabe k (bancoIni d) := by
    intro i hi
    rw [←vals i hi]; exact cota _
  have eq := decodifica xs k (bancoIni d) 0 (by
    intro j hj; simp only [Nat.zero_add]
    rw [←vals j (by omega)]
    exact recupera (cel j))
  rw [ln] at eq
  refine ⟨k,cab,?_⟩
  rw [←Operacion.subeSur bar,Operacion.fila,Anchos.filaEstado,eq]
  exact congrArg (List.map vNuevo) (by simpa [xs,colores,cabBits] using col)

private theorem tramoNulo (d m i n : Nat) (hi : 0<i) :
    Anchos.tramo (fun _ => m) (bancoIni d) i n=apagados (List.replicate n m) := by
  have nulo : bloque m 0=(false,List.replicate m false) := by
    have vz : numero (false::List.replicate m false)=0 := by
      have gen (a : Nat) : numero (List.replicate a false)=0 := by
        induction a with
        | zero => rfl
        | succ a ih => simp [List.replicate_succ,H2.BitsE.numero,ih]
      simp [H2.BitsE.numero,gen]
    have h := recupera (false,List.replicate m false)
    simpa [vz] using h
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Anchos.tramo,ih (i+1) (by omega)]
    simp [bancoIni,Nat.ne_of_gt hi,nulo,apagados,List.replicate_succ]

theorem uniformeAnchos (d m : Nat) (cabe : d<2^(m+2)) :
    ∃ ns ss : List Nat, ns.length=40*(m+2) ∧ packLista 2 ns=d ∧ (∀ x∈ns,x≤1) ∧
      Barrido 0 ns ss 124 ∧ ss.map vAnt=Anchos.filaEstado (fun _ => m+1) ⟨213,bancoIni d⟩ := by
  obtain ⟨ns,ss,ln,dto,bits,f,col⟩ := uniforme d m cabe
  refine ⟨ns,ss,ln,dto,bits,f,?_⟩
  change ss.map vAnt=colores 213 (bloque (m+1) (bancoIni d 0)::Anchos.tramo (fun _ => m+1) (bancoIni d) 1 39)
  rw [tramoNulo d (m+1) 1 39 (by decide)]
  exact col

theorem uniformeFisica (d m : Nat) (cabe : d<2^(m+2)) :
    ∃ ns ss : List Nat, ns.length=40*(m+2) ∧ packLista 2 ns=d ∧ (∀ x∈ns,x≤1) ∧
      Barrido 0 ns ss 124 ∧ ss=Operacion.fila (fun _ => m+1) 213 (bancoIni d) := by
  obtain ⟨ns,ss,ln,dt,bt,f,co⟩ := uniformeAnchos d m cabe
  refine ⟨ns,ss,ln,dt,bt,f,?_⟩
  rw [←Operacion.subeSur f,co,Operacion.fila]

#print axioms desdeBarrido
#print axioms uniformeFisica
#print axioms uniformeAnchos
end H22.Pistas.Inicio
