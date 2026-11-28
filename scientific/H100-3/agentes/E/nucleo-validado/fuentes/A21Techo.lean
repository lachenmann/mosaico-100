import A21Base
import REGDigitos

namespace H21.Fichas
open H11.Balance (pack extPack)
open H11.Bloques (geometrica)
open H2.FilaE (bandas marcado normales)
open H100.Interprete (Banco)

def packLista (R : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x+R*packLista R xs

theorem packListaInd (R : Nat) (xs : List Nat) :
    packLista R xs=pack R xs.length (fun i => xs[i]?.getD 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x+R*packLista R xs=x+R*pack R xs.length (fun i => xs[i]?.getD 0)
    rw [ih]

def valorBits (R w n : Nat) := packLista R ((palabra w n).map Bool.toNat)

theorem bitsDePack (R w : Nat) (f : Nat → Nat) (bits : ∀ i<w, f i≤1) :
    valorBits R w (pack 2 w f)=pack R w f := by
  induction w generalizing f with
  | zero => rfl
  | succ w ih =>
    let g := fun i => f (i+1)
    let t := pack 2 w g
    have head : f 0≤1 := bits 0 (by omega)
    have hdiv : (f 0+2*t)/2=t := by omega
    have bit : (decide ((f 0+2*t)%2=1)).toNat=f 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp head with z|z <;> simp [z]
    change (decide ((f 0+2*t)%2=1)).toNat+R*valorBits R w ((f 0+2*t)/2)=f 0+R*pack R w g
    rw [bit,hdiv,ih g (fun i hi => bits _ (by omega))]

private theorem anexa (R : Nat) (xs ys : List Nat) :
    packLista R (xs++ys)=packLista R xs+R^xs.length*packLista R ys := by
  induction xs with
  | nil => simp [packLista]
  | cons x xs ih =>
    simp only [List.cons_append,packLista,List.length_cons,ih,Nat.pow_succ,Nat.mul_add]
    ac_rfl

private theorem serieConcat (R u v : Nat) :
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

private theorem dosEntradas (R k e p : Nat) (W : Nat) :
    pack W 40 (fun j => valorBits R (k+1) (H12.Aristas.inicial e p j)) =
    valorBits R (k+1) e+W*valorBits R (k+1) p := by
  change valorBits R (k+1) e+W*(valorBits R (k+1) p+W*pack W 38
    (fun i => valorBits R (k+1) (H12.Aristas.inicial e p (i+2))))=_
  have h : pack W 38 (fun i => valorBits R (k+1) (H12.Aristas.inicial e p (i+2)))=0 := by
    rw [←packResto W 38]
    apply extPack
    intro i _
    unfold H12.Aristas.inicial
    simp [show i+2≠1 by omega,bitsCero]
  simp only [h,Nat.mul_zero,Nat.add_zero]

theorem techoCanonico (R w e p : Nat) (hw : 0<w) :
    packLista R (tope w e p)=geometrica R (40*w)+2*geometrica (R^w) 40+
      (valorBits R w e+R^w*valorBits R w p)+2 := by
  cases w with
  | zero => omega
  | succ k =>
    let b := H12.Aristas.inicial e p
    have hh : packLista R (tope (k+1) e p)=packLista R (bandas (tramo k b 0 40))+2 := by
      let x := bloque k (b 0)
      let tail := normales x.2 ++ bandas (tramo k b 1 39)
      change 5+x.1.toNat+R*packLista R tail=(3+x.1.toNat+R*packLista R tail)+2
      omega
    rw [hh,bandasEmpacadas]
    simp only [Nat.zero_add,b,dosEntradas]

theorem techoPack (R w e p : Nat) (hw : 0<w) (f g : Nat → Nat)
    (hf : ∀ i<w, f i≤1) (hg : ∀ i<w, g i≤1) (he : e=pack 2 w f) (hp : p=pack 2 w g) :
    packLista R (tope w e p)=geometrica R (40*w)+2*geometrica (R^w) 40+
      (pack R w f+R^w*pack R w g)+2 := by
  rw [techoCanonico _ _ _ _ hw,he,hp,bitsDePack _ _ _ hf,bitsDePack _ _ _ hg]

#print axioms techoCanonico
#print axioms techoPack
end H21.Fichas
