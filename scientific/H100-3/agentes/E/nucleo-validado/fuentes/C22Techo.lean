import A21Techo
import Entrada21
namespace H22.Techo
open H11.Balance (pack extPack)
open H11.Bloques (geometrica)
open H2.FilaE (bandas marcado normales)
open H21.Fichas
open H100.Interprete (Banco Estado)

def fila (k m : Nat) (s : Estado) : List Nat :=
  let x := bloque k (s.reg 0)
  (5+2*s.pc+x.1.toNat)::(normales x.2++bandas (tramo k s.reg 1 m))

def techo (k m e p : Nat) := fila k (m+1) ⟨0,H12.Aristas.inicial e p⟩

private theorem anexa (R : Nat) (xs ys : List Nat) :
    packLista R (xs++ys)=packLista R xs+R^xs.length*packLista R ys := by
  induction xs with
  | nil => simp [packLista]
  | cons x xs ih =>
    simp only [List.cons_append,packLista,List.length_cons,ih,Nat.pow_succ,Nat.mul_add]
    ac_rfl

theorem serieConcat (R u v : Nat) :
    geometrica R (u+v)=geometrica R u+R^u*geometrica R v := by
  induction u with
  | zero => simp [geometrica]
  | succ u ih =>
    rw [Nat.succ_add,geometrica,ih,geometrica,Nat.pow_succ,Nat.mul_add]
    ac_rfl

private theorem normalesEmpacados (R : Nat) (xs : List Bool) :
    packLista R (normales xs)=geometrica R xs.length+packLista R (xs.map Bool.toNat) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change 1+b.toNat+R*packLista R (normales xs)=
      1+R*geometrica R xs.length+(b.toNat+R*packLista R (xs.map Bool.toNat))
    rw [ih,Nat.mul_add]; ac_rfl

private theorem marcadoEmpacado (R k n : Nat) :
    packLista R (marcado (bloque k n))=geometrica R (k+1)+2+valorBits R (k+1) n := by
  change 3+_+R*packLista R (normales (palabra k (n/2)))=
    1+R*geometrica R k+2+(_+R*packLista R ((palabra k (n/2)).map Bool.toNat))
  rw [normalesEmpacados,longitudPalabra,Nat.mul_add]
  simp only [bloque]; omega

private theorem bandasEmpacadas (R k : Nat) (b : Banco) (i t : Nat) :
    packLista R (bandas (tramo k b i t))=geometrica R (t*(k+1))+
      2*geometrica (R^(k+1)) t + pack (R^(k+1)) t (fun j => valorBits R (k+1) (b (i+j))) := by
  induction t generalizing i with
  | zero => simp [tramo,bandas,packLista,geometrica,pack]
  | succ t ih =>
    let W := R^(k+1)
    change packLista R (marcado (bloque k (b i)) ++ bandas (tramo k b (i+1) t))=_
    rw [anexa,marcadoEmpacado,ih]
    have hl : (marcado (bloque k (b i))).length=k+1 := by simp [marcado,bloque,normales]
    rw [hl,show (t+1)*(k+1)=(k+1)+t*(k+1) by rw [Nat.succ_mul,Nat.add_comm],
      serieConcat R (k+1) (t*(k+1)),
      show geometrica (R^(k+1)) (t+1)=1+R^(k+1)*geometrica (R^(k+1)) t from rfl,pack]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,Nat.mul_add,Nat.mul_one]
    ac_rfl

private theorem bitsCero (R w : Nat) : valorBits R w 0=0 := by
  induction w with
  | zero => rfl
  | succ w ih => change 0+R*valorBits R w 0=0; rw [ih,Nat.mul_zero]

private theorem packResto (B n : Nat) : pack B n (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => change 0+B*pack B n (fun _ => 0)=0; rw [ih,Nat.mul_zero]

private theorem dosEntradas (R k e p m : Nat) (W : Nat) :
    pack W (m+2) (fun j => valorBits R (k+1) (H12.Aristas.inicial e p j)) =
    valorBits R (k+1) e+W*valorBits R (k+1) p := by
  change valorBits R (k+1) e+W*(valorBits R (k+1) p+W*pack W m
    (fun i => valorBits R (k+1) (H12.Aristas.inicial e p (i+2))))=_
  have h : pack W m (fun i => valorBits R (k+1) (H12.Aristas.inicial e p (i+2)))=0 := by
    rw [←packResto W m]
    apply extPack
    intro i _
    unfold H12.Aristas.inicial
    simp [show i+2≠1 by omega,bitsCero]
  simp only [h,Nat.mul_zero,Nat.add_zero]


theorem techoCanonico (R k m e p : Nat) :
    packLista R (techo k m e p)=geometrica R ((m+2)*(k+1))+2*geometrica (R^(k+1)) (m+2)+
      (valorBits R (k+1) e+R^(k+1)*valorBits R (k+1) p)+2 := by
  let b := H12.Aristas.inicial e p
  have hh : packLista R (techo k m e p)=packLista R (bandas (tramo k b 0 (m+2)))+2 := by
    let x := bloque k (b 0)
    let tail := normales x.2 ++ bandas (tramo k b 1 (m+1))
    change 5+x.1.toNat+R*packLista R tail=(3+x.1.toNat+R*packLista R tail)+2
    omega
  rw [hh,bandasEmpacadas]
  simp only [Nat.zero_add,b,dosEntradas]

theorem agrupaGeometrica (R w m : Nat) :
    geometrica R (m*w)=geometrica (R^w) m*geometrica R w := by
  induction m with
  | zero => simp [geometrica]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*w) w,serieConcat,ih]
    change _=(1+R^w*geometrica (R^w) m)*geometrica R w
    rw [Nat.add_mul,Nat.one_mul]; ac_rfl

theorem techoFactor (R k m e p I : Nat)
    (bits : I=valorBits R (k+1) e+R^(k+1)*valorBits R (k+1) p) :
    packLista R (techo k m e p)=
      geometrica (R^(k+1)) (m+2)*(geometrica R (k+1)+2)+I+2 := by
  rw [techoCanonico,agrupaGeometrica,←bits,Nat.mul_add]
  ac_rfl

#print axioms techoFactor
end H22.Techo
