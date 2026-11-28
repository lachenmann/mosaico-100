import Std

namespace H21.Tres

structure Terna where
  x : Nat
  y : Nat
  z : Nat

def Toca (a : Nat) (t : Terna) : Prop := a=t.x ∨ a=t.y ∨ a=t.z

theorem perfiles (productos sumas : Nat) (h : productos+sumas≤3) :
    productos≤1 ∨ sumas=0 ∨ (productos=2 ∧ sumas=1) := by omega

theorem incidencia (e p : Nat) (m n a : Terna)
    (he : Toca e m ∨ Toca e n ∨ Toca e a) (hp : Toca p m ∨ Toca p n ∨ Toca p a) :
    (Toca e m ∨ Toca e n ∨ Toca p m ∨ Toca p n) ∨ (Toca e a ∧ Toca p a) := by
  rcases he with h|h|h <;> rcases hp with k|k|k <;> simp_all

/-- La suma expresa también una resta reorganizada. El primer emparejamiento
    aplicable resuelve la tercera posición. Las clases de hilo pueden repetirse. -/
def ancla (e p : Nat) (E P : Int) (t : Terna) : Nat × Int :=
  if t.x=e ∧ t.y=p then (t.z,E+P)
  else if t.x=p ∧ t.y=e then (t.z,P+E)
  else if t.x=e ∧ t.z=p then (t.y,P-E)
  else if t.x=p ∧ t.z=e then (t.y,E-P)
  else if t.y=e ∧ t.z=p then (t.x,P-E)
  else (t.x,E-P)

theorem eliminaSuma (e p : Nat) (t : Terna) (v : Nat → Int) (E P : Int)
    (ne : e≠p) (hE : v e=E) (hP : v p=P) (et : Toca e t) (pt : Toca p t) :
    v t.x+v t.y=v t.z ↔ v (ancla e p E P t).1=(ancla e p E P t).2 := by
  unfold ancla
  repeat' split
  all_goals grind [Toca]

/-- Un operando con valor conocido es un coeficiente entero fijo. -/
theorem eliminaFactor (p : Nat) (a : Int) (v : Nat → Int) (t : Terna)
    (anclado : v p=a) (hx : t.x=p ∨ t.y=p) :
    (v t.x*v t.y=v t.z) ↔
      (if t.x=p then a*v t.y=v t.z else a*v t.x=v t.z) := by
  split
  · rename_i h; rw [h,anclado]
  · rename_i h; rw [hx.resolve_left h,anclado,Int.mul_comm]

/-- Recorre [-n,n] usando un tipo finito, incluidos los divisores negativos. -/
def candidato (n : Nat) (i : Fin (2*n+1)) : Int := (i.val : Int)-(n : Int)

theorem eliminaResultado (x y : Int) (n : Nat) (hn : 0<n) :
    x*y=(n : Int) ↔ ∃ i : Fin (2*n+1), let d := candidato n i
      d≠0 ∧ d∣(n : Int) ∧ x=d ∧ y=(n : Int)/d := by
  constructor
  · intro prod
    have nx : x≠0 := by intro h; simp [h] at prod; omega
    have ny : y≠0 := by intro h; simp [h] at prod; omega
    have absprod : x.natAbs*y.natAbs=n := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs prod
    have bound := Nat.le_mul_of_pos_right x.natAbs (Int.natAbs_pos.mpr ny)
    have interval : -(n : Int)≤x ∧ x≤(n : Int) := by
      rw [absprod] at bound
      cases x <;> simp_all [Int.natAbs] <;> omega
    let i : Fin (2*n+1) := ⟨(x+(n : Int)).toNat,by omega⟩
    have eq : candidato n i=x := by dsimp [candidato,i]; omega
    refine ⟨i,?_⟩
    dsimp only
    rw [eq]
    exact ⟨nx,⟨y,prod.symm⟩,rfl,by rw [←prod,Int.mul_ediv_cancel_left _ nx]⟩
  · rintro ⟨i,_,hd,rfl,rfl⟩
    exact Int.mul_ediv_cancel_of_dvd hd

theorem factoresNegativos : (-1 : Int)*(-1)=1 ∧
    candidato 1 ⟨0,by decide⟩ = -1 := by decide

#print axioms perfiles
#print axioms incidencia
#print axioms eliminaSuma
#print axioms eliminaFactor
#print axioms eliminaResultado
end H21.Tres
