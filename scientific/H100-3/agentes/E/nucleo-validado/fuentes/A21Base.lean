import H2Banco40
import BancosIniciales

namespace H21.Fichas
open H2.FilaE (Bloque bandas normales marcado Lee)
open H2.FichasE (literal)
open H2.BitsE
open H100.Interprete (Estado Banco pon)

def palabra : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2=1) :: palabra w (n/2)

@[simp] theorem longitudPalabra (w n : Nat) : (palabra w n).length=w := by
  induction w generalizing n <;> simp_all [palabra]

theorem valorPalabra (w n : Nat) (h : n<2^w) : numero (palabra w n)=n := by
  induction w generalizing n with
  | zero => simp [palabra,numero] at *; omega
  | succ w ih =>
    rw [Nat.pow_succ] at h
    simp only [palabra,numero,ih (n/2) (by omega)]
    by_cases b : n%2=1 <;> simp [b] <;> omega

def bloque (k n : Nat) : Bloque := (decide (n%2=1),palabra k (n/2))

def tramo (k : Nat) (b : Banco) : Nat → Nat → List Bloque
  | _,0 => []
  | i,t+1 => bloque k (b i) :: tramo k b (i+1) t

@[simp] theorem longitudTramo (k : Nat) (b : Banco) (i t : Nat) :
    (tramo k b i t).length=t := by
  induction t generalizing i <;> simp_all [tramo]

theorem concatenaTramo (k : Nat) (b : Banco) (i n t : Nat) :
    tramo k b i (n+t)=tramo k b i n ++ tramo k b (i+n) t := by
  induction n generalizing i with
  | zero => simp [tramo]
  | succ n ih =>
    rw [Nat.succ_add]; simp only [tramo,List.cons_append,List.cons.injEq,true_and]
    rw [ih]; congr 2 <;> omega

theorem congrTramo (k : Nat) (b c : Banco) (i t : Nat)
    (h : ∀ j, i≤j → j<i+t → b j=c j) : tramo k b i t=tramo k c i t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [tramo,h i (by omega) (by omega),List.cons.injEq,true_and]
    exact ih (i+1) (fun j lo hi => h j (by omega) (by omega))

def colores (pc : Nat) : List Bloque → List Nat
  | [] => []
  | x::xs => (5+2*pc+x.1.toNat)::(normales x.2 ++ bandas xs)

def filaEstado (k : Nat) (s : Estado) := colores s.pc (tramo k s.reg 0 40)
def tope (w e p : Nat) := filaEstado (w-1) ⟨0,H12.Aristas.inicial e p⟩

abbrev Fila := Lee (fun f => f∈literal) 0

inductive Filas : Nat → List Nat → List Nat → Prop where
  | fin (xs) : Filas 0 xs xs
  | paso {h xs ys zs} : Fila xs ys → Filas h ys zs → Filas (h+1) xs zs

def Rectangulo (e p w h : Nat) : Prop :=
  0<w ∧ 0<h ∧ e<2^w ∧ p<2^w ∧ Filas h (tope w e p) (List.replicate (40*w) 0)

theorem largoBandas (k : Nat) (b : Banco) (i n : Nat) :
    (bandas (tramo k b i n)).length=n*(k+1) := by
  induction n generalizing i with
  | zero => simp [tramo,bandas]
  | succ n ih =>
    change (marcado (bloque k (b i)) ++ bandas (tramo k b (i+1) n)).length=_
    simp [marcado,bloque,normales,ih,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem largoFila (k : Nat) (s : Estado) : (filaEstado k s).length=40*(k+1) := by
  change ((5+2*s.pc+(bloque k (s.reg 0)).1.toNat)::(normales (bloque k (s.reg 0)).2 ++
    bandas (tramo k s.reg 1 39))).length=_
  simp [normales,bloque,largoBandas]; omega

theorem cabPositiva (k : Nat) (s : Estado) :
    ∃ x xs, filaEstado k s=x::xs ∧ 0<x := by
  refine ⟨_,_,rfl,?_⟩
  change 0<5+2*s.pc+(bloque k (s.reg 0)).1.toNat
  omega

end H21.Fichas
