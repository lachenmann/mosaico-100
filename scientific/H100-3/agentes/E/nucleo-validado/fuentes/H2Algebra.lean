import Circuito

namespace H2.Cert
open H100.Circuito

inductive Atomo where
  | corte (n : Nat)
  | nombre (s : String)
  deriving DecidableEq, Ord

inductive Term where
  | atom (x : Atomo)
  | num (n : Nat)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq

abbrev Mon := List (Atomo × Nat)
abbrev Pol := List (Mon × Int)

def em (v : Atomo → Int) : Mon → Int
  | [] => 1
  | (a,n)::xs => (v a)^n * em v xs

def ep (v : Atomo → Int) : Pol → Int
  | [] => 0
  | (m,c)::xs => c * em v m + ep v xs

def et (v : Atomo → Int) : Term → Int
  | .atom x => v x
  | .num n => n
  | .add a b => et v a + et v b
  | .sub a b => et v a - et v b
  | .mul a b => et v a * et v b

def inserta (a : Atomo) (n : Nat) : Mon → Mon
  | [] => [(a,n)]
  | (b,k)::xs => if a = b then (b,n+k)::xs
    else if compare a b == .lt then (a,n)::(b,k)::xs
    else (b,k)::inserta a n xs

theorem inserta_ok (v : Atomo → Int) (a : Atomo) (n : Nat) (m : Mon) :
    em v (inserta a n m) = v a ^ n * em v m := by
  induction m with
  | nil => simp [inserta, em]
  | cons h t ih =>
    obtain ⟨b,k⟩ := h
    simp only [inserta]; split
    · rename_i eq; subst b; simp [em, Int.pow_add, Int.mul_assoc]
    · split
      · rfl
      · simp only [em, ih]; ac_rfl

def mm : Mon → Mon → Mon
  | [], y => y
  | (a,n)::xs, y => inserta a n (mm xs y)

theorem mm_ok (v : Atomo → Int) (x y : Mon) : em v (mm x y) = em v x * em v y := by
  induction x with
  | nil => simp [mm, em]
  | cons h t ih => rcases h with ⟨a,n⟩; simp [mm, inserta_ok, ih, em, Int.mul_assoc]

def comparaM : Mon → Mon → Ordering
  | [], [] => .eq
  | [], _::_ => .lt
  | _::_, [] => .gt
  | (a,n)::xs, (b,k)::ys =>
    (compare a b).then ((compare n k).then (comparaM xs ys))

def sumaCoef (m : Mon) (c : Int) : Pol → Pol
  | [] => if c = 0 then [] else [(m,c)]
  | (k,d)::xs => if m = k then if c+d = 0 then xs else (k,c+d)::xs
    else if comparaM m k == .lt then if c = 0 then (k,d)::xs else (m,c)::(k,d)::xs
    else (k,d)::sumaCoef m c xs

theorem sumaCoef_ok (v : Atomo → Int) (m : Mon) (c : Int) (p : Pol) :
    ep v (sumaCoef m c p) = c*em v m + ep v p := by
  induction p with
  | nil => simp only [sumaCoef]; split <;> simp_all [ep]
  | cons h t ih =>
    rcases h with ⟨k,d⟩
    simp only [sumaCoef]; split
    · rename_i eq; subst k; split
      · rename_i hz
        have h := congrArg (fun n : Int => n * em v m) hz
        simp only [Int.add_mul, Int.zero_mul] at h
        simp only [ep]; omega
      · simp [ep, Int.add_mul, Int.add_assoc]
    · split
      · split <;> simp_all [ep]
      · simp only [ep, ih]; ac_rfl

def pp : Pol → Pol → Pol
  | [], q => q
  | (m,c)::xs, q => sumaCoef m c (pp xs q)

theorem pp_ok (v : Atomo → Int) (p q : Pol) : ep v (pp p q) = ep v p + ep v q := by
  induction p with
  | nil => simp [ep, pp]
  | cons h t ih => rcases h with ⟨m,c⟩; simp [pp, sumaCoef_ok, ih, ep, Int.add_assoc]

def escala (m : Mon) (c : Int) : Pol → Pol
  | [] => []
  | (k,d)::xs => sumaCoef (mm m k) (c*d) (escala m c xs)

theorem escala_ok (v : Atomo → Int) (m : Mon) (c : Int) (q : Pol) :
    ep v (escala m c q) = (c*em v m)*ep v q := by
  induction q with
  | nil => simp [ep, escala]
  | cons h t ih =>
    rcases h with ⟨k,d⟩
    simp only [escala, sumaCoef_ok, mm_ok, ih, ep, Int.mul_add]; ac_rfl

def prod : Pol → Pol → Pol
  | [], _ => []
  | (m,c)::xs, q => pp (escala m c q) (prod xs q)

theorem prod_ok (v : Atomo → Int) (p q : Pol) : ep v (prod p q) = ep v p * ep v q := by
  induction p with
  | nil => simp [prod, ep]
  | cons h t ih => rcases h with ⟨m,c⟩; simp [prod, pp_ok, escala_ok, ih, ep, Int.add_mul]

def norm : Term → Pol
  | .atom x => [([(x,1)],1)]
  | .num n => sumaCoef [] n []
  | .add a b => pp (norm a) (norm b)
  | .sub a b => pp (norm a) (escala [] (-1) (norm b))
  | .mul a b => prod (norm a) (norm b)

theorem norm_ok (v : Atomo → Int) (t : Term) : ep v (norm t) = et v t := by
  induction t <;> simp_all [norm, et, ep, em, sumaCoef_ok, escala_ok, pp_ok, prod_ok,
    Int.sub_eq_add_neg, Int.pow_one]

def coincide (a b : Term) := if a = b then true else decide (norm a = norm b)

theorem coincide_ok (v : Atomo → Int) {a b : Term} (h : coincide a b = true) :
    et v a = et v b := by
  simp only [coincide] at h; split at h
  · congr 1
  · rw [←norm_ok, ←norm_ok, of_decide_eq_true h]

#print axioms coincide_ok
end H2.Cert
