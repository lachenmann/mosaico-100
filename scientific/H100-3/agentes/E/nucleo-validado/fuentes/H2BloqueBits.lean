import Std

namespace H2.BitsE

def numero : List Bool → Nat
  | [] => 0
  | b::xs => 2*numero xs + b.toNat

theorem palabra_ext (x y : List Bool) (hl : x.length=y.length) (hv : numero x=numero y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b x ih =>
    cases y with
    | nil => simp at hl
    | cons d y =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hl
      cases b <;> cases d <;> simp [numero,Bool.toNat] at hv
      all_goals first | omega | exact congrArg _ (ih y hl (by omega))

theorem igualdad (x y : List Bool) : x=y ↔ x.length=y.length ∧ numero x=numero y :=
  ⟨fun h => h ▸ ⟨rfl,rfl⟩,fun h => palabra_ext x y h.1 h.2⟩

def ante (b : Bool) : Option (List Bool) → Option (List Bool)
  | none => none
  | some xs => some (b::xs)

@[simp] theorem ante_nil (b : Bool) (t : Option (List Bool)) : ante b t ≠ some [] := by
  cases t <;> simp [ante]
@[simp] theorem ante_cons (b d : Bool) (t : Option (List Bool)) (ys : List Bool) :
    ante b t = some (d::ys) ↔ b=d ∧ t=some ys := by cases t <;> simp [ante]

def sube : List Bool → Option (List Bool)
  | [] => none
  | false::xs => some (true::xs)
  | true::xs => ante false (sube xs)

def baja : List Bool → Option (List Bool)
  | [] => none
  | true::xs => some (false::xs)
  | false::xs => ante true (baja xs)

theorem sube_iff (x y : List Bool) : sube x=some y ↔
    x.length=y.length ∧ numero y=numero x+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [sube,numero]
  | cons b x ih =>
    cases y with
    | nil => cases b <;> simp [sube]
    | cons d y =>
      cases b <;> cases d <;> simp [sube,numero,Bool.toNat,ih]
      all_goals first | omega | rw [igualdad x y]; omega

theorem baja_iff (x y : List Bool) : baja x=some y ↔
    x.length=y.length ∧ numero x=numero y+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [baja,numero]
  | cons b x ih =>
    cases y with
    | nil => cases b <;> simp [baja]
    | cons d y =>
      cases b <;> cases d <;> simp [baja,numero,Bool.toNat,ih]
      all_goals first | omega | rw [igualdad x y]; omega

def ceros : List Bool → Bool
  | [] => true
  | true::_ => false
  | false::xs => ceros xs

theorem ceros_iff (x : List Bool) : ceros x=true ↔ numero x=0 := by
  induction x with
  | nil => decide
  | cons b x ih => cases b <;> simp [ceros,numero,Bool.toNat,ih] <;> omega

theorem cota (x : List Bool) : numero x<2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih => cases b <;> simp [numero,Nat.pow_succ,Bool.toNat] <;> omega

theorem desborda (x : List Bool) : sube x=none ↔ numero x+1=2^x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    cases b with
    | false => simp [sube,numero,Bool.toNat,Nat.pow_succ]; omega
    | true =>
      have h (t : Option (List Bool)) : ante false t=none ↔ t=none := by cases t <;> simp [ante]
      simp [sube,h,ih,numero,Nat.pow_succ,Bool.toNat]
      omega

theorem prestamo (x : List Bool) : baja x=none ↔ numero x=0 := by
  induction x with
  | nil => decide
  | cons b x ih =>
    cases b with
    | true => simp [baja,numero,Bool.toNat]
    | false =>
      have h (t : Option (List Bool)) : ante true t=none ↔ t=none := by cases t <;> simp [ante]
      simp [baja,h,numero,Bool.toNat,ih]; omega

#print axioms sube_iff
#print axioms baja_iff
#print axioms ceros_iff
#print axioms desborda
#print axioms prestamo
end H2.BitsE
