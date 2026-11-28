import C22Prefijo
import C22Banco
namespace H22.Recorte
open H2.FichasE H2.FilaE H22.Prefijo H22.Banco
set_option maxRecDepth 65536
set_option maxHeartbeats 0

inductive Camino : Nat → List Ficha → Nat → Prop where
  | nil (a) : Camino a [] a
  | cons (f : Ficha) {fs e} (h : f∈literal) (c : Camino f.este fs e) : Camino f.oeste (f::fs) e

def marcas (fs : List Ficha) := (fs.map (fun f => marca f.norte)).sum

theorem saldo {w e fs} (c : Camino w fs e) (inter : ∀ f∈fs, 0<f.oeste) :
    deuda e=deuda w-marcas fs := by
  induction c with
  | nil => simp [marcas]
  | cons f hf c ih =>
    have h := (propiedades _ hf).2.2.2.2.1 (inter f (by simp))
    rw [ih (by intro a ha; exact inter a (by simp [ha])),h]
    simp [marcas,Nat.sub_sub]

private theorem reemplaza (f : Ficha) (hf : f∈literal) (modo : f.este=1 ∨ f.este=4 ∨ f.este=5) :
    (⟨f.oeste,0,f.norte,f.sur⟩ : Ficha)∈literal := by
  have cmp : literal.all (fun x => decide ((x.este=1 ∨ x.este=4 ∨ x.este=5) →
    (0,x.sur) ∈ (if x.oeste=0 then cabecera x.norte else interior x.oeste x.norte)))=true := by decide
  have opt := of_decide_eq_true ((List.all_eq_true.mp cmp) _ hf)
  have ok := opt modo
  apply (fichaGlobal _).mpr
  rcases (fichaGlobal _).mp hf with ⟨k,hk,w,n,_⟩|⟨o,lo,n,ln,_⟩
  · exact .inl ⟨k,hk,w,n,by simpa [w] using ok⟩
  · exact .inr ⟨o,lo,n,ln,by simpa [show f.oeste≠0 by omega] using ok⟩

private theorem caminoVacio {w e} (c : Camino w [] e) : w=e := by cases c; rfl

theorem cierra {w e fs} (c : Camino w fs e) (noV : fs≠[]) (modo : e=1 ∨ e=4 ∨ e=5) :
    LeeF w (fs.map Ficha.norte) (fs.map Ficha.sur) := by
  induction c with
  | nil => contradiction
  | @cons f fs e hf resto ih =>
    by_cases z : fs=[]
    · subst fs
      have eq := caminoVacio resto
      exact .paso (reemplaza _ hf (eq ▸ modo)) .borde
    · exact .paso hf (ih z modo)

/-- A la derecha de los 40 primeros registros hay otra marca. Tras las 39
marcas interiores se puede cerrar la última ficha con las mismas caras verticales. -/
theorem recorta39 (cab sig : Ficha) (xs : List Ficha) (e : Nat)
    (cc : cab∈literal) (cs : sig∈literal) (c : Camino cab.este xs e)
    (inter : ∀ f∈xs,0<f.oeste) (num : 39≤marcas xs)
    (next : sig.oeste=e) (m : marca sig.norte=1) :
    LeeF cab.oeste ((cab::xs).map Ficha.norte) ((cab::xs).map Ficha.sur) := by
  have h := saldo c inter
  have d : deuda cab.este≤39 := by
    unfold deuda
    split
    · have := Nat.mod_lt (cab.este-6) (by decide : 0<39)
      omega
    · omega
  have de : deuda e=0 := by omega
  have e6 : e<6 := by
    by_cases z : 6≤e
    · simp [deuda,z] at de
    · omega
  have ne := (propiedades sig cs).2.2.2.2.2.1 m
  have nw := (propiedades sig cs).2.1
  have low : sig.norte≤4 := by
    unfold marca at m
    split at m <;> omega
  have ep : e≠0 := by omega
  have modo : e=1 ∨ e=4 ∨ e=5 := by omega
  exact cierra (.cons cab cc c) (by simp) modo

#print axioms recorta39
end H22.Recorte
