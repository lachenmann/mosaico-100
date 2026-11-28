import Std

namespace H22.Pistas
structure Estado where
  pc : Nat
  x : Nat
  k : Nat
  o : Nat
  t : Nat
deriving DecidableEq

def paso (s : Estado) : Estado :=
  match s.pc with
  | 213 => {s with pc:=214,o:=s.o+1}
  | 214 => match s.o with
    | 0 => {s with pc:=217}
    | o+1 => {s with pc:=215,o:=o}
  | 215 => match s.x with
    | 0 => {s with pc:=222}
    | x+1 => {s with pc:=216,x:=x}
  | 216 => {s with pc:=214,t:=s.t+1}
  | 217 => {s with pc:=218,k:=s.k+1}
  | 218 => match s.t with
    | 0 => {s with pc:=220}
    | t+1 => {s with pc:=219,t:=t}
  | 219 => {s with pc:=218,o:=s.o+1}
  | 220 => {s with pc:=221,o:=s.o+1}
  | 221 => {s with pc:=214,o:=s.o+1}
  | 222 => match s.o with
    | 0 => {s with pc:=223}
    | o+1 => {s with pc:=222,o:=o}
  | 223 => match s.t with
    | 0 => {s with pc:=0}
    | t+1 => {s with pc:=224,t:=t}
  | 224 => {s with pc:=225,x:=s.x+1}
  | 225 => match s.k with
    | 0 => {s with pc:=212}
    | k+1 => {s with pc:=223,k:=k}
  | _ => s

inductive Camino : Estado → Estado → Prop
  | refl (s) : Camino s s
  | mas {s v} : Camino (paso s) v → Camino s v

private theorem trans {s v f} (a : Camino s v) (b : Camino v f) : Camino s f := by
  induction a with
  | refl => exact b
  | mas _ ih => exact .mas (ih b)

private theorem descuenta (n x k o t : Nat) :
    Camino ⟨214,n+x,k,n+o,t⟩ ⟨214,x,k,o,t+n⟩ := by
  induction n generalizing t with
  | zero => simp only [Nat.zero_add,Nat.add_zero]; exact .refl _
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_add]
    apply Camino.mas; apply Camino.mas; apply Camino.mas
    change Camino ⟨214,n+x,k,n+o,t+1⟩ _
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (t+1)

private theorem restaura (n x k o : Nat) :
    Camino ⟨218,x,k,o,n⟩ ⟨220,x,k,o+n,0⟩ := by
  induction n generalizing o with
  | zero => rw [Nat.add_zero]; exact .mas (.refl _)
  | succ n ih =>
    apply Camino.mas; apply Camino.mas
    change Camino ⟨218,x,k,o+1,n⟩ _
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (o+1)

private theorem exito (x k : Nat) :
    Camino ⟨214,2*k+1+x,k,2*k+1,0⟩ ⟨214,x,k+1,2*(k+1)+1,0⟩ := by
  have d := descuenta (2*k+1) x k 0 0
  simp only [Nat.add_zero,Nat.zero_add] at d
  apply trans d
  apply Camino.mas; apply Camino.mas
  apply trans (restaura (2*k+1) x (k+1) 0)
  simp only [Nat.zero_add]
  apply Camino.mas; apply Camino.mas
  change Camino ⟨214,x,k+1,2*k+1+1+1,0⟩ _
  rw [show 2*k+1+1+1=2*(k+1)+1 by omega]; exact .refl _

private theorem cuadrados (n r : Nat) :
    Camino ⟨214,n*n+r,0,1,0⟩ ⟨214,r,n,2*n+1,0⟩ := by
  induction n generalizing r with
  | zero => simp; exact .refl _
  | succ n ih =>
    rw [show (n+1)*(n+1)+r=n*n+(2*n+1+r) by grind]
    exact trans (ih _) (exito r n)

private theorem limpia (o k e : Nat) :
    Camino ⟨222,0,k,o,e⟩ ⟨223,0,k,0,e⟩ := by
  induction o with
  | zero => exact .mas (.refl _)
  | succ o ih => exact .mas ih

private theorem reparte (n x p : Nat) :
    Camino ⟨223,x,n+p,0,n⟩ ⟨0,x+n,p,0,0⟩ := by
  induction n generalizing x with
  | zero => simp; exact .mas (.refl _)
  | succ n ih =>
    rw [Nat.succ_add]
    apply Camino.mas; apply Camino.mas; apply Camino.mas
    change Camino ⟨223,x+1,n+p,0,n⟩ _
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x+1)

theorem inversa (e p : Nat) :
    Camino ⟨213,(e+p)*(e+p)+e,0,0,0⟩ ⟨0,e,p,0,0⟩ := by
  apply Camino.mas
  apply trans (cuadrados (e+p) e)
  let z := 2*(e+p)-e
  have ep : 2*(e+p)+1=e+(z+1) := by dsimp [z]; omega
  have d := descuenta e 0 (e+p) (z+1) 0
  simp only [Nat.add_zero,Nat.zero_add] at d
  rw [ep]
  apply trans d
  apply Camino.mas; apply Camino.mas
  apply trans (limpia z (e+p) e)
  simpa only [Nat.zero_add] using reparte e 0 p

#print axioms inversa
end H22.Pistas
