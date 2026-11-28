import C21Producto
import H2Fichas
import Mosaico162

namespace H21.Constantes
open H2.FichasE H21.Producto H100.Circuito
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

abbrev D : Nat := 2^22
abbrev q : Nat := 1163
abbrev M : Nat := 430
def ficha (j : Nat) : Ficha := literal[j]?.getD ⟨0,0,0,0⟩
def o (j : Nat) := (ficha j).oeste
def e (j : Nat) := (ficha j).este
def n (j : Nat) := (ficha j).norte
def s (j : Nat) := (ficha j).sur
def indices (cero : Bool) := (List.range q).filter (fun j => (o j == 0) == cero)
def kw := eleccion D (indices false)
def kz := eleccion D (indices true)
def c0 := col D q (q-1) (fun _ => 1)+col D q (3*q-1) (fun j => M-o j)+
  col D q (5*q-1) (fun j => M-n j)
def ce := col D q (3*q-1) e
def cs := col D q (5*q-1) s
def d0 := D^(q-1)
def d1 := D^(3*q-1)
def d2 := D^(5*q-1)
def obs := (D-1)*(d0+d1+d2)
def obj := d0+M*(d1+d2)

theorem fis65 : H2.Mosaico162.dag 65=.cte (D^(6*q)) := by rfl
theorem fis66 : H2.Mosaico162.dag 66=.cte kw := by rfl
theorem fis67 : H2.Mosaico162.dag 67=.cte (kw-kz) := by rfl
theorem fis68 : H2.Mosaico162.dag 68=.cte c0 := by rfl
theorem fis69 : H2.Mosaico162.dag 69=.cte ce := by rfl
theorem fis70 : H2.Mosaico162.dag 70=.cte cs := by rfl
theorem fis71 : H2.Mosaico162.dag 71=.cte d2 := by rfl
theorem fis72 : H2.Mosaico162.dag 72=.cte obs := by rfl
theorem fis73 : H2.Mosaico162.dag 73=.cte obj := by rfl
theorem orden : kz≤kw := by decide
theorem margen : 5*(q*M)+M<D := by decide

theorem ficha_mem (j : Nat) (hj : j<q) : ficha j∈literal := by
  have h : j<literal.length := by simpa only [numero] using hj
  simp only [ficha,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem ..

theorem exhaustiva (f : Ficha) (h : f∈literal) : ∃ j<q, ficha j=f := by
  obtain ⟨j,hj,hf⟩ := List.mem_iff_getElem.mp h
  refine ⟨j,by simpa only [numero] using hj,?_⟩
  simpa only [ficha,List.getElem?_eq_getElem hj,Option.getD_some] using hf

#print axioms fis66
#print axioms fis68
#print axioms fis69
#print axioms fis70
#print axioms exhaustiva
end H21.Constantes
