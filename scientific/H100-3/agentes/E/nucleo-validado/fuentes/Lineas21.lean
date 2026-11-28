import A21Base
import H2FilaBits

namespace H21.Lineas
open H2.FichasE H2.FilaE H21.Fichas

def toma (n : Nat) (f : Nat → α) : List α :=
  match n with
  | 0 => []
  | n+1 => f 0 :: toma n (fun j => f (j+1))

@[simp] theorem largo (n : Nat) (f : Nat → α) : (toma n f).length=n := by
  induction n generalizing f <;> simp_all [toma]

theorem ext (n : Nat) {f g : Nat → α} (e : ∀ i<n, f i=g i) : toma n f=toma n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [toma,e 0 (by omega),List.cons.injEq,true_and]; exact ih (fun i hi => e _ (by omega))

theorem punto (n : Nat) {f g : Nat → α} (e : toma n f=toma n g) (i : Nat) (hi : i<n) :
    f i=g i := by
  induction n generalizing f g i with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,v⟩ := List.cons.inj e
    cases i with
    | zero => exact u
    | succ i => exact ih v i (by omega)

theorem deLista (xs : List α) (a : α) : toma xs.length (fun i => xs[i]?.getD a)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [List.length_cons,toma,List.getElem?_cons_zero,
      Option.getD_some,List.getElem?_cons_succ,List.cons.injEq,true_and] using ih

theorem constante (n : Nat) (a : α) : toma n (fun _ => a)=List.replicate n a := by
  induction n <;> simp_all [toma,List.replicate_succ]

theorem crea (t : Nat) (f : Nat → Ficha) (bord : Nat → Nat)
    (per : ∀ i<t, f i∈literal) (w : ∀ i<t,(f i).oeste=bord i)
    (e : ∀ i<t,(f i).este=bord (i+1)) (fin : bord t=0) :
    Lee (fun x => x∈literal) (bord 0) (toma t (fun i => (f i).norte)) (toma t (fun i => (f i).sur)) := by
  induction t generalizing f bord with
  | zero => simpa only [toma,fin] using (Lee.borde : Lee (fun x => x∈literal) 0 [] [])
  | succ t ih =>
    let g := fun i => f (i+1)
    let b := fun i => bord (i+1)
    have col := ih g b (fun i hi => per _ (by omega)) (fun i hi => w _ (by omega))
      (fun i hi => e _ (by omega)) fin
    change Lee _ (bord 0) ((f 0).norte::_) ((f 0).sur::_)
    apply Lee.paso (e:=bord 1) _ col
    simpa only [←w 0 (by omega),←e 0 (by omega)] using per 0 (by omega)

structure Testigos (a : Nat) (xs ys : List Nat) where
  f : Nat → Ficha
  borde : Nat → Nat
  inicial : borde 0=a
  finaliza : borde xs.length=0
  per : ∀ i<xs.length, f i∈literal
  oeste : ∀ i<xs.length, (f i).oeste=borde i
  este : ∀ i<xs.length, (f i).este=borde (i+1)
  norte : toma xs.length (fun i => (f i).norte)=xs
  sur : toma xs.length (fun i => (f i).sur)=ys

theorem lee {a xs ys} (r : Lee (fun x => x∈literal) a xs ys) : Nonempty (Testigos a xs ys) := by
  induction r with
  | borde => exact ⟨⟨fun _ => ⟨0,0,0,0⟩,fun _ => 0,rfl,rfl,by simp,by simp,by simp,rfl,rfl⟩⟩
  | @paso w e n s ns ss per _ ih =>
    obtain ⟨u⟩ := ih
    let f : Nat → Ficha := Nat.rec (motive:=fun _ => Ficha) ⟨w,e,n,s⟩ (fun i _ => u.f i)
    let b : Nat → Nat := Nat.rec (motive:=fun _ => Nat) w (fun i _ => u.borde i)
    refine ⟨⟨f,b,rfl,u.finaliza,?_,?_,?_,?_,?_⟩⟩
    · intro i hi; cases i with
      | zero => exact per
      | succ i => exact u.per i (by simpa using hi)
    · intro i hi; cases i with
      | zero => rfl
      | succ i => exact u.oeste i (by simpa using hi)
    · intro i hi; cases i with
      | zero => exact u.inicial.symm
      | succ i => exact u.este i (by simpa using hi)
    · exact congrArg (n::·) u.norte
    · exact congrArg (s::·) u.sur

theorem interior {a xs ys} (u : Testigos a xs ys) (lim : ∀ c∈xs.tail, c≤4)
    (i : Nat) (hi : i<xs.length) (hp : 0<i) : (u.f i).oeste≠0 := by
  have p := punto xs.length (u.norte.trans (deLista xs 0).symm) i hi
  have low : xs[i]∈xs.tail := by
    cases xs with
    | nil => simp at hi
    | cons x xs =>
      cases i with
      | zero => omega
      | succ i => exact List.getElem_mem (l:=xs) (n:=i) (by simpa using hi)
  have bound := lim _ low
  simp only [List.getElem?_eq_getElem hi,Option.getD_some] at p
  have ok := (fichaGlobal (u.f i)).mp (u.per i hi)
  rcases ok with ⟨k,_,_,h,_⟩|h <;> omega

#print axioms lee
#print axioms crea
end H21.Lineas
