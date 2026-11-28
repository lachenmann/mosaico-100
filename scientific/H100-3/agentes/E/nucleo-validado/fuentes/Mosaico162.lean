import MosaicoLiteral

namespace H2.Mosaico162
open H100.Circuito H2.Literal
set_option maxHeartbeats 0
set_option maxRecDepth 16384
noncomputable def f : Tabla Nodo := mosaico% "mosaico-pell-conjunto" "fis"
noncomputable def r : Tabla Nodo := mosaico% "mosaico-pell-conjunto" "raw"
def nf : Nat := mosaico% "mosaico-pell-conjunto" "nf"
def nr : Nat := mosaico% "mosaico-pell-conjunto" "nr"
def cantidad : Nat := mosaico% "mosaico-pell-conjunto" "cantidad"
noncomputable def dag := grafo f nf
noncomputable def formulas := grafo r nr
noncomputable def pares : Tabla (Nat × Nat) := mosaico% "mosaico-pell-conjunto" "pf"
noncomputable def crudos : Tabla (Nat × Nat) := mosaico% "mosaico-pell-conjunto" "pr"
noncomputable def mp : Tabla Nat := mosaico% "mosaico-pell-conjunto" "mp"
noncomputable def rg : Tabla Nat := mosaico% "mosaico-pell-conjunto" "rg"
noncomputable def t (i : Nat) : Testigo := (mp.leer i,regla (rg.leer i))
noncomputable def puerta (i : Nat) := if i<nr then localOK formulas dag t nf i else true
noncomputable def par (i : Nat) := if i<cantidad then chequea crudos pares t nr i else true
theorem filas : cantidad=41 := by rfl
theorem chequeoG : todos puerta 9 0=true := by rfl
theorem chequeoP : todos par 7 0=true := by rfl
theorem chequeoO : todos (fun i => (dag i).orden i) 9 0=true := by rfl
theorem coste : recuento dag 9 0=(46,32,84) := by rfl
theorem despues (i : Nat) (h : 512≤i) : dag i=.cte 0 := by
  have z : nf≤512 := by decide
  simp [dag,grafo,show ¬i<nf by omega]
theorem extremos (σ : String → Int) (i : Nat) (hi : i<41) :
    valor formulas σ (crudos.leer i).1=valor dag σ (pares.leer i).1 ∧
    valor formulas σ (crudos.leer i).2=valor dag σ (pares.leer i).2 := by
  apply cadaPar (t:=t) (n:=nr) (h:=nf) (l:=cantidad) _ _ _ σ i (filas ▸ hi)
  · intro j hj; have z : nr≤512 := by decide
    simpa [puerta,hj] using todos_correcto 9 0 j chequeoG (by omega) (by change j<512; omega)
  · intro j; by_cases hj : j<512
    · exact todos_correcto 9 0 j chequeoO (by omega) hj
    · rw [despues j (by omega)]; rfl
  · intro j hj
    simpa [par,hj] using todos_correcto 7 0 j chequeoP (by omega) (by have := filas; change j<128; omega)
theorem sistema (σ : String → Int) :
    (∀ i<41, valor formulas σ (crudos.leer i).1=valor formulas σ (crudos.leer i).2) ↔
    (∀ i<41, valor dag σ (pares.leer i).1=valor dag σ (pares.leer i).2) := by
  constructor <;> intro h i hi <;> obtain ⟨a,b⟩ := extremos σ i hi
  · exact a.symm.trans ((h i hi).trans b)
  · exact a.trans ((h i hi).trans b.symm)
#print axioms coste
#print axioms sistema
end H2.Mosaico162
