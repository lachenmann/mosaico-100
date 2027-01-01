import Forma24

namespace E24.Filas
open E23.Sub E22.Cifras Mosaico96.Enlace
def sig (f : Nat → Nat) : Nat → Nat := fun i => f (i+1)
def total : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | n+1, f => f 0 + total n (sig f)
def dot (D : Nat) : Nat → Nat → (Nat → Nat) → Nat
 | 0, _, _ => 0
 | n+1, x, f => (x%D)*f 0 + dot D n (x/D) (sig f)
def alta (D n x : Nat) (f : Nat → Nat) := dot D n (x/D) f
def equil (k : Nat) (f : Nat → Nat) (i : Nat) := if i=k then total k f%2 else f i
def marca (D k x : Nat) (f : Nat → Nat) := alta D (k+1) x (equil k f) % 2

variable {D a n i k : Nat}
theorem agrega (n : Nat) (f : Nat → Nat) : total (n+1) f = total n f + f n := by
  induction n generalizing f with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total,Nat.add_assoc]
    rfl

theorem iguales {f g : Nat → Nat} (h : ∀ i<n, f i=g i) : total n f = total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [total,total,h 0 (by omega),ih (f:=sig f) (g:=sig g) (fun i hi => h (i+1) (by omega))]

theorem par (k : Nat) (f : Nat → Nat) : total (k+1) (equil k f)%2=0 := by
  have h : total k (equil k f) = total k f :=
    iguales (fun i hi => by simp [equil, Nat.ne_of_lt hi])
  rw [agrega,h,show equil k f k=total k f%2 by simp [equil]]
  omega

theorem pleno (hd : 8≤D) (n : Nat) (f : Nat → Nat) :
    dot D n (unos D n) f = total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [dot,unos,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (show 1<D by omega),Nat.zero_add,Nat.mod_eq_of_lt (show 1<D by omega),
        Nat.one_mul,ih,total]

theorem omite (hr : D=2^a) (hd : 8≤D) (hi : i<n) (f : Nat → Nat) :
    dot D n (unos D n-D^i) f + f i = total n f := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [unos,dot,total]
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.add_sub_cancel_left,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by omega),
          Nat.zero_mul,Nat.zero_add,pleno hd,Nat.add_comm]
    | succ i =>
      have hi : i<n := by omega
      have ge := Nat.mul_le_mul_left D (alto hd hr hi).1
      rw [Nat.pow_succ',show 1+D*unos D n-D*D^i=1+D*(unos D n-D^i) by rw [Nat.mul_sub];omega,
          Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (show 1<D by omega),Nat.zero_add,Nat.mod_eq_of_lt (show 1<D by omega),
          Nat.one_mul,Nat.add_assoc]
      rw [←ih hi (sig f)]
      rfl

theorem ordinaria (hr : D=2^a) (hd : 8≤D) (hi : i<n) (f : Nat → Nat) :
    alta D n (ord D n i) f + f i = total n f := by
  have ge := Nat.mul_le_mul_left D (alto hd hr hi).1
  rw [alta,ord,K,Nat.pow_succ',show 7+D*unos D n-D*D^i=7+D*(unos D n-D^i) by rw [Nat.mul_sub];omega,
      Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show 7<D by omega),Nat.zero_add]
  exact omite hr hd hi f

theorem seleccion (hr : D=2^a) (hd : 8≤D) (hi : i<k+1) (f : Nat → Nat) :
    marca D k (ord D (k+1) i) f = equil k f i % 2 := by
  unfold marca
  have := ordinaria hr hd hi (equil k f)
  have := par k f
  omega

theorem antes (hr : D=2^a) (hd : 8≤D) (hi : i<k) (f : Nat → Nat) :
    marca D k (ord D (k+1) i) f = f i % 2 := by
  rw [seleccion hr hd (by omega)]
  simp [equil,Nat.ne_of_lt hi]

theorem origen (hd : 8≤D) (k : Nat) (f : Nat → Nat) (b : Bool) :
    marca D k (sem D (k+1) b) f = 0 := by
  have hb : resto b≤4 := by cases b <;> decide
  rw [marca,alta,sem,show K D (k+1)-resto b=(7-resto b)+D*unos D (k+1) by unfold K;omega,
          Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (show 7-resto b<D by omega),
          Nat.zero_add,pleno hd,par]

theorem vacia (D k : Nat) (f : Nat → Nat) : marca D k 0 f=0 := by
  have h (n : Nat) (g : Nat → Nat) : dot D n 0 g=0 := by
    induction n generalizing g with
    | zero => rfl
    | succ n ih => simp [dot,ih]
  simp [marca,alta,h]

#print axioms par
#print axioms ordinaria
#print axioms seleccion
#print axioms antes
#print axioms origen
#print axioms vacia
end E24.Filas
