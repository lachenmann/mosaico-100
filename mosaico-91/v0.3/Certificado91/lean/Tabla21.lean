import Diagonal20
import MaquinaBanco
namespace E21.Tabla
open E19.Barrido E19.Contadores E19.Carga H100.Interprete

abbrev PC := Fin 213
abbrev R := Reg (E20.Par.Aux (Fin 38))

def pc (k : Nat) : PC := ⟨k%213, Nat.mod_lt _ (by decide)⟩
def idx : Nat → R
  | 0 => .peso
  | 1 => .tmp
  | k+2 => .aux (.otro ⟨k%38,Nat.mod_lt _ (by decide)⟩)

def salto (k : Nat) : Op PC R := .lee (pc k) (fun _ => pc k)

def traduce : Option Instr → Op PC R
  | some (.inc i j) => .inc (idx i) (pc j)
  | some (.dec i z s) => .dec (idx i) (pc z) (pc s)
  | some (.salta j) => salto j
  | some .acepta => salto 211
  | some .rechaza | none => salto 212

def maquina : Programa PC R where
  inicio := pc 0
  fin := pc 211
  codigo k := traduce (programa k.val)

def bien (k : Nat) : Option Instr → Bool
  | some (.inc i j) => decide (i<40 ∧ j<213)
  | some (.dec i z s) => decide (i<40 ∧ z<213 ∧ s<213)
  | some (.salta j) => decide (j<213)
  | some .acepta => decide (k=211)
  | some .rechaza => decide (k=212)
  | none => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem comprobado : ∀ k : PC, bien k.val (programa k.val)=true := by decide

theorem cotas {k : Nat} (h : k<213) : bien k (programa k)=true :=
  comprobado ⟨k,h⟩

theorem codigo {k : Nat} (h : k<213) :
    maquina.codigo (pc k)=traduce (programa k) := by
  simp only [maquina,pc,Nat.mod_eq_of_lt h]

theorem distinto {i j : Nat} (hi : i<40) (hj : j<40) (h : idx i=idx j) : i=j := by
  match i,j with
  | 0,0 | 1,1 => rfl
  | 0,1 | 1,0 | 0,_+2 | 1,_+2 | _+2,0 | _+2,1 => cases h
  | a+2,b+2 =>
    simp only [idx,Reg.aux.injEq,E20.Par.Aux.otro.injEq,Fin.mk.injEq] at h
    omega

def Rel (b : Banco) (f : R → Nat) : Prop := ∀ i, i<40 → f (idx i)=b i

theorem sube {b : Banco} {f : R → Nat} (h : Rel b f)
    {i : Nat} (hi : i<40) :
    Rel (pon b i (b i+1)) (agrega (idx i) f) := by
  intro j hj
  simp only [pon,agrega]
  by_cases he : j=i
  · subst j; simp [h i hi]
  · have ne : idx j≠idx i := fun e => he (distinto hj hi e)
    simp [ne,he,h j hj]

theorem baja {b : Banco} {f : R → Nat} (h : Rel b f)
    {i v : Nat} (hi : i<40) (hv : b i=v+1) :
    Rel (pon b i v) (quita (idx i) f) := by
  intro j hj
  simp only [pon,quita]
  by_cases he : j=i
  · subst j; simp [h i hi,hv]
  · have ne : idx j≠idx i := fun e => he (distinto hj hi e)
    simp [ne,he,h j hj]

theorem inicio (i p : Nat) : Rel (H12.Maquina.banco (H12.Maquina.inicial i p)) (reg 0 i p) := by
  intro j hj
  iterate 40 (cases j <;> first | rfl | rename_i j)

#print axioms cotas
#print axioms codigo
#print axioms distinto
#print axioms sube
#print axioms baja
#print axioms inicio
end E21.Tabla
