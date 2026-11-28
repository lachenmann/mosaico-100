import REGDigitos

namespace H2.A2
open H11.Balance (pack)
open H11.REGDigitos (digito)
open H11.Bloques (geometrica)

private theorem distribuye (B f t z c : Nat) :
    (f+B*t)+2*(z+B*c) = (f+2*z)+B*(t+2*c) := by
  simp only [Nat.mul_add]
  ac_rfl

private theorem separaCabeza (B e t k l : Nat) (hb : 0<B) (he : e<B) (ht : t<B)
    (eq : e+B*k=t+B*l) : e=t ∧ k=l := by
  have baja := congrArg (· % B) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt ht] at baja
  rw [baja] at eq
  exact ⟨baja,Nat.mul_left_cancel hb (Nat.add_left_cancel eq)⟩

theorem recuperaBits (H w e : Nat) (f g : Nat → Nat)
    (he : e<2*H) (b : ∀ i, i<w → f i≤1) (a : ∀ i, i<w → g i<H)
    (ec : e+(2*H)*pack (2*H) w g = pack (2*H) w f + 2*pack (2*H) w g) :
    e = pack 2 w f := by
  induction w generalizing e f g with
  | zero => simpa [pack] using ec
  | succ w ih =>
    let B := 2*H
    let t := pack B w (fun i => f (i+1))
    let c := pack B w (fun i => g (i+1))
    change e+B*(g 0+B*c)=(f 0+B*t)+2*(g 0+B*c) at ec
    rw [distribuye] at ec
    have g0 := a 0 (by omega)
    have f0 := b 0 (by omega)
    have ⟨lo,hi⟩ := separaCabeza B _ _ _ _ (by dsimp [B]; omega) he
      (by dsimp [B]; omega) ec
    have tail := ih (g 0) (fun i => f (i+1)) (fun i => g (i+1)) (by omega)
      (fun i h => b _ (by omega)) (fun i h => a _ (by omega)) hi
    simpa only [pack,←tail] using lo

theorem fabricaCocientes (H w : Nat) (f : Nat → Nat) (hb : 0<H)
    (b : ∀ i, i<w → f i≤1) (lim : pack 2 w f < 2*H) :
    ∃ g : Nat → Nat, (∀ i, i<w → g i<H) ∧
      pack 2 w f + (2*H)*pack (2*H) w g = pack (2*H) w f + 2*pack (2*H) w g := by
  induction w generalizing f with
  | zero => exact ⟨fun _ => 0,by omega,by simp [pack]⟩
  | succ w ih =>
    let ft := fun i => f (i+1)
    let t := pack 2 w ft
    have head : pack 2 (w+1) f = f 0+2*t := rfl
    have small : t<H := by rw [head] at lim; omega
    obtain ⟨g,guard,eq⟩ := ih ft (fun i hi => b (i+1) (by omega)) (by omega)
    let cons : Nat → Nat := fun i => match i with | 0 => t | k+1 => g k
    refine ⟨cons,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact small
      | succ i => exact guard i (by omega)
    · rw [head]
      change f 0+2*t+(2*H)*(t+(2*H)*pack (2*H) w g) =
        f 0+(2*H)*pack (2*H) w ft+2*(t+(2*H)*pack (2*H) w g)
      rw [distribuye]; exact congrArg (fun k => f 0+2*t+(2*H)*k) eq

theorem guardaTransporte (d w e E : Nat) (hd : 0<d) (he : e<2^(d+1)) :
    let R := 2^(d+1)
    let G := geometrica R w
    (E &&& G = E ∧ ∃ c : Nat, E=e+(R-2)*c ∧ c &&& (2^d*G)=0) ↔
    ∃ f : Nat → Nat, (∀ i, i<w → f i≤1) ∧ E=pack R w f ∧ e=pack 2 w f := by
  let R := 2^(d+1)
  let H := 2^d
  let G := geometrica R w
  have hp : 0<H := Nat.two_pow_pos _
  have rel : R=2*H := by simp [R,H,Nat.pow_succ,Nat.mul_comm]
  have hp' : 1<H := by
    change 2^0 < 2^d
    exact Nat.pow_lt_pow_right (by decide) hd
  have grande : 2<R := by omega
  have eLim : e<R := he
  have unidad := H11.REGDigitos.unidades R w
  have gRan : G<R^w := by
    rw [show G=pack R w (fun _ => 1) from unidad.symm]
    exact H11.REGDigitos.rangoPack _ _ _ (by omega) (fun _ _ => by omega)
  have gDigit (i : Nat) (hi : i<w) : digito R G i=1 := by
    rw [show G=pack R w (fun _ => 1) from unidad.symm]
    exact H11.REGDigitos.cifraPack _ _ _ (by omega) (fun _ _ => by omega) i hi
  have reparte (c : Nat) : (R-2)*c + 2*c = R*c := by
    rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
  change (E &&& G = E ∧ ∃ c : Nat, E=e+(R-2)*c ∧ c &&& (H*G)=0) ↔
    ∃ f : Nat → Nat, (∀ i, i<w → f i≤1) ∧ E=pack R w f ∧ e=pack 2 w f
  constructor
  · rintro ⟨incl,c,eq,guard⟩
    have leG : E≤G := incl ▸ Nat.and_le_right
    have eRan : E<R^w := by omega
    have cLe := Nat.le_mul_of_pos_left c (show 0<R-2 by omega)
    have cRan : c<R^w := by omega
    let f := digito R E
    let g := digito R c
    have er := H11.REGDigitos.reconstruye R w E (by omega) eRan
    have cr := H11.REGDigitos.reconstruye R w c (by omega) cRan
    have localIncl := (H11.REGDigitos.inclusion (d+1) w E G eRan).mp incl
    have bits (i : Nat) (hi : i<w) : f i≤1 := by
      have li := localIncl i hi
      change f i &&& digito R G i=f i at li
      rw [gDigit i hi] at li
      exact li ▸ Nat.and_le_right
    have bajo := (H11.REGDigitos.guardaAlta d w c cRan).mp guard
    have ec : e+R*c=E+2*c := by have := reparte c; omega
    refine ⟨f,bits,er.symm,?_⟩
    apply recuperaBits H w e f g (by omega) bits bajo
    rw [←rel]; exact (by simpa only [g,f,er,cr] using ec)
  · rintro ⟨f,bits,rfl,rfl⟩
    have fran (i : Nat) (hi : i<w) : f i<R := by have := bits i hi; omega
    have eRan := H11.REGDigitos.rangoPack R w f (by omega) fran
    constructor
    · apply (H11.REGDigitos.inclusion (d+1) w _ G eRan).mpr
      intro i hi
      change digito R (pack R w f) i &&& digito R G i = digito R (pack R w f) i
      rw [gDigit i hi,H11.REGDigitos.cifraPack R w f (by omega) fran i hi]
      have fi := bits i hi
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp fi with h|h <;> rw [h] <;> decide
    · obtain ⟨g,gb,eq⟩ := fabricaCocientes H w f hp bits (by omega)
      let c := pack R w g
      have gr (i : Nat) (hi : i<w) : g i<R := by have := gb i hi; omega
      have cr := H11.REGDigitos.rangoPack R w g (by omega) gr
      refine ⟨c,?_,?_⟩
      · rw [←rel] at eq
        change pack 2 w f + R*c=pack R w f+2*c at eq
        have := reparte c
        omega
      · apply (H11.REGDigitos.guardaAlta d w c cr).mpr
        intro i hi
        change digito R (pack R w g) i < H
        rw [H11.REGDigitos.cifraPack R w g (by omega) gr i hi]
        exact gb i hi

#print axioms guardaTransporte
end H2.A2
