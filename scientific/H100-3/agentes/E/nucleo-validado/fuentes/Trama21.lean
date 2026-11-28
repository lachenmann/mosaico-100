import Lineas21
import A21Marcas

namespace H21.Trama
open H21.Lineas H21.Fichas H2.FichasE

structure Trama (b h : Nat) (xs zs : List Nat) where
  color : Nat → Nat → Ficha
  borde : Nat → Nat → Nat
  corte : Nat → List Nat
  primero : corte 0=xs
  ultimo : corte h=zs
  dentro : ∀ r<h, ∀ i<b, color r i∈literal
  izq : ∀ r<h, borde r 0=0
  der : ∀ r<h, borde r b=0
  intPos : ∀ r<h, ∀ i<b, 0<i → (color r i).oeste≠0
  oeste : ∀ r<h, ∀ i<b, (color r i).oeste=borde r i
  este : ∀ r<h, ∀ i<b, (color r i).este=borde r (i+1)
  norte : ∀ r<h, toma b (fun i => (color r i).norte)=corte r
  sur : ∀ r<h, toma b (fun i => (color r i).sur)=corte (r+1)

theorem deMarcadas {h xs zs} (q : FilasMarcadas h xs zs) (b : Nat) (hb : xs.length=b) :
    Nonempty (Trama b h xs zs) := by
  induction q with
  | fin xs =>
    exact ⟨⟨fun _ _ => ⟨0,0,0,0⟩,fun _ _ => 0,fun _ => xs,rfl,rfl,by simp,by simp,by simp,
      by simp,by simp,by simp,by simp,by simp⟩⟩
  | @paso h xs ys zs lim fila tail ih =>
    obtain ⟨f⟩ := lee fila
    have hys : ys.length=b := by rw [←f.sur,largo,hb]
    obtain ⟨g⟩ := ih hys
    let c : Nat → Nat → Ficha := fun r => r.casesOn f.f g.color
    let e : Nat → Nat → Nat := fun r => r.casesOn f.borde g.borde
    let l : Nat → List Nat := fun r => r.casesOn xs g.corte
    refine ⟨⟨c,e,l,rfl,g.ultimo,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · intro r hr i hi; cases r with
      | zero => exact f.per _ (hb ▸ hi)
      | succ r => exact g.dentro r (by omega) i hi
    · intro r hr; cases r with
      | zero => exact f.inicial
      | succ r => exact g.izq r (by omega)
    · intro r hr; cases r with
      | zero => change f.borde b=0; rw [←hb]; exact f.finaliza
      | succ r => exact g.der r (by omega)
    · intro r hr i hi hp; cases r with
      | zero => exact interior f lim _ (hb ▸ hi) hp
      | succ r => exact g.intPos r (by omega) i hi hp
    · intro r hr i hi; cases r with
      | zero => exact f.oeste i (hb ▸ hi)
      | succ r => exact g.oeste r (by omega) i hi
    · intro r hr i hi; cases r with
      | zero => exact f.este i (hb ▸ hi)
      | succ r => exact g.este r (by omega) i hi
    · intro r hr; cases r with
      | zero =>
        change toma b (fun i => (f.f i).norte)=xs
        exact (congrArg (fun k => toma k (fun i => (f.f i).norte)) hb).symm.trans f.norte
      | succ r => exact g.norte r (by omega)
    · intro r hr; cases r with
      | zero =>
        change toma b (fun i => (f.f i).sur)=g.corte 0
        exact (congrArg (fun k => toma k (fun i => (f.f i).sur)) hb).symm.trans
          (f.sur.trans g.primero.symm)
      | succ r => exact g.sur r (by omega)

theorem aFilas {b h xs zs} (t : Trama b h xs zs) : Filas h xs zs := by
  have desde (r m : Nat) (hr : r+m≤h) : Filas m (t.corte r) (t.corte (r+m)) := by
    induction m generalizing r with
    | zero => exact .fin _
    | succ m ih =>
      have rlim : r<h := by omega
      have fila := crea b (t.color r) (t.borde r) (t.dentro r rlim) (t.oeste r rlim)
        (t.este r rlim) (t.der r rlim)
      rw [t.izq r rlim,t.norte r rlim,t.sur r rlim] at fila
      exact .paso fila (by simpa only [Nat.succ_add,Nat.add_succ] using ih (r+1) (by omega))
  simpa only [Nat.zero_add,t.primero,t.ultimo] using desde 0 h (by omega)

#print axioms deMarcadas
#print axioms aFilas
end H21.Trama
