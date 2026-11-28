import C21Seleccion
import A21Techo

namespace H23.Semilla
open H11.Balance H11.Bloques H11.REGDigitos H21.Producto

theorem codifica (R w D : Nat) (f : Nat → Nat) :
    pack R w (fun i => 1+(D-1)*f i)=geometrica R w+(D-1)*pack R w f := by
  rw [suma R w (fun _ => 1) (fun i => (D-1)*f i),unidades,packEscalar]

theorem leeResiduo {R w t D I cola : Nat} (f dig : Nat → Nat)
    (hr : D<R) (hd : 1<D) (bit : ∀ i<w, f i≤1) (hi : I≤geometrica R w)
    (pri : ∀ i<w, dig i=1+(D-1)*f i)
    (fis : pack R (w+t) dig=R^w*cola+(geometrica R w+(D-1)*I)) :
    I=pack R w f := by
  have bajo : pack R w dig=geometrica R w+(D-1)*pack R w f :=
    (extPack _ _ _ _ pri).trans (codifica R w D f)
  have h1 : pack R w dig<R^w := by
    apply rangoPack _ _ _ (by omega)
    intro i il
    rw [pri i il]
    have b := bit i il
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b with z|z <;> simp [z] <;> omega
  have h2 : geometrica R w+(D-1)*I<R^w := by
    have b := banda R w (by omega)
    have hI := Nat.mul_le_mul_left (D-1) hi
    have hD := Nat.mul_le_mul_right (geometrica R w) (show D≤R-1 by omega)
    have id : D=1+(D-1) := by omega
    conv at hD => lhs; rw [id,Nat.add_mul,Nat.one_mul]
    omega
  rw [packConcat] at fis
  have eq := congrArg (fun z => z % R^w) fis
  change (pack R w dig+R^w*_)%R^w=(R^w*cola+_)%R^w at eq
  rw [Nat.add_comm (R^w*cola),Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,bajo] at eq
  exact (Nat.mul_left_cancel (by omega : 0<D-1) (Nat.add_left_cancel eq)).symm

theorem formaResiduo {R w t D : Nat} (f dig : Nat → Nat)
    (pri : ∀ i<w, dig i=1+(D-1)*f i) :
    pack R (w+t) dig=R^w*pack R t (fun i=>dig (w+i))+
      (geometrica R w+(D-1)*pack R w f) := by
  rw [packConcat,extPack _ _ _ _ pri,codifica,Nat.add_comm]

#print axioms leeResiduo
#print axioms formaResiduo
end H23.Semilla
