import Entrada21
import Rectangulo21
namespace H22.DEntrada
open H11.Bloques H21.Fichas H21.Entrada H11.Balance H11.REGDigitos
set_option maxHeartbeats 1500000

private theorem bajo {R : Nat} (rp : 0<R) (k n : Nat) (pe : n<2^k) :
    valorBits R (k+1) n < geometrica R (k+1) := by
  induction k generalizing n with
  | zero =>
    have nn : n=0 := by simpa using pe
    subst n; simp [valorBits,palabra,packLista,geometrica]
  | succ k ih =>
    change (decide (n%2=1)).toNat+R*valorBits R (k+1) (n/2)<1+R*geometrica R (k+1)
    have hn : n/2<2^k := by rw [Nat.pow_succ] at pe; omega
    have h := Nat.mul_lt_mul_of_pos_left (ih _ hn) rp
    cases decide (n%2=1) <;> simp at * <;> omega

theorem fabrica {d k e p : Nat} (hd : 0<d) (he : e<2^(d+1)) (hp : p<2^(d+1))
    (pe : 1<e) (we : e<2^k) (wp : p<2^k) :
    let R := 2^(d+1)
    let W := R^(k+1)
    let G := (W+1)*geometrica R (k+1)
    ∃ I c, 0<I ∧ 0<c ∧ I<G ∧ I &&& G=I ∧ I=e+W*p+(R-2)*c ∧
      c &&& (2^d*G+(2^d-1)*R^k)=0 ∧
      pack R (40*(k+1)) (superior (k+1) e p)=geometrica R (40*(k+1))+2*geometrica W 40+I+2 := by
  intro R W G
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ k)
  obtain ⟨I,c,pi_,inc,eq,seam,roof⟩ := H21.Entrada.fabrica hd he hp (by omega : 0<e)
    (Nat.lt_of_lt_of_le we bound) (Nat.lt_of_lt_of_le wp bound)
  have can : I=valorBits R (k+1) e+W*valorBits R (k+1) p := by
    obtain ⟨f,g,bf,bg,ii,ef,pg⟩ :=
      (H21.Transporte.conjunta d k e p I hd he hp).mp ⟨inc,c,eq,seam⟩
    rw [ef,pg,bitsDePack _ _ _ bf,bitsDePack _ _ _ bg,ii]
  have rp : 0<R := Nat.two_pow_pos _
  have rr : 1<R := Nat.one_lt_two_pow (by omega)
  have wform : W=R*R^k := by simp only [W,Nat.pow_succ,Nat.mul_comm]
  have res (n : Nat) : valorBits R (k+1) n%R=(decide (n%2=1)).toNat := by
    change ((decide (n%2=1)).toNat+R*valorBits R k (n/2))%R=_
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
    cases decide (n%2=1) <;> simp <;> omega
  have ir : I%R=(decide (e%2=1)).toNat := by
    rw [can,wform,Nat.mul_assoc,Nat.add_mul_mod_self_left,res]
  have cp : 0<c := by
    apply Nat.pos_of_ne_zero
    intro hz
    have iz : I=e+W*p := by simpa [hz] using eq
    rw [iz,wform,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he] at ir
    have ble : (decide (e%2=1)).toNat≤1 := by cases decide (e%2=1) <;> decide
    omega
  have small : I<G := by
    have h1 := bajo rp k e we
    have h2 := Nat.mul_le_mul_left W (Nat.le_of_lt (bajo rp k p wp))
    rw [can]; dsimp only [G]; rw [Nat.add_mul,Nat.one_mul]
    omega
  refine ⟨I,c,pi_,cp,small,?_,eq,?_,roof⟩
  · simpa only [G,Nat.add_comm W 1] using inc
  · simpa only [G,Nat.add_comm W 1] using seam

theorem rectAncho {e p : Nat} (he : 0<e) (hp : 0<p) (em : H11.Fuente.Emite e p) :
    ∃ k l, e<2^k ∧ p<2^k ∧ Rectangulo e p (k+1) (l+1) := by
  obtain ⟨b,cam⟩ := (enlaceI e p he hp).mp em
  obtain ⟨n,cn⟩ := H12.ComposicionPasos.conLongitud cam
  obtain ⟨u,hu⟩ := historiaConstruye cn (by decide : 0<213) rfl
  obtain ⟨cab,_⟩ := hu u (Nat.le_refl _)
  obtain ⟨cab2,fil⟩ := hu (u+1) (Nat.le_succ _)
  exact ⟨u+1,n,cab 0 (by decide),cab 1 (by decide),Nat.zero_lt_succ _,
    Nat.zero_lt_succ _,cab2 0 (by decide),cab2 1 (by decide),fil⟩

#print axioms fabrica
#print axioms rectAncho
end H22.DEntrada
