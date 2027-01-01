import Std
/- MOSAICO. Etapa 15. Interfaz de la cola sin constantes fijadas.
   Se reproducen separa y bitBajo de Bloques.lean y Puente23.lean
   (A. Peña y colaboradores). Adaptación de Geometria92.lean.
   SPDX-License-Identifier: GPL-3.0-only
-/
namespace Etapa15.Puerto

theorem separa (w x y u v : Nat) (hx : x<2^w) (hy : y<2^w) :
    ((x+2^w*u) &&& (y+2^w*v))=0 ↔ (x &&& y)=0 ∧ (u &&& v)=0 := by
  let a := x+2^w*u
  let b := y+2^w*v
  let z := a &&& b
  have hp := Nat.two_pow_pos w
  have low : z%(2^w) = x &&& y := by
    change (a &&& b)%(2^w) = _
    rw [Nat.and_mod_two_pow]
    simp only [a,b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have high : z/(2^w)=u &&& v := by
    change (a &&& b)/(2^w)=_
    rw [←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
    simp only [a,b,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.zero_add]
  change z=0 ↔ _
  constructor
  · intro h
    rw [←low,←high,h]
    simp
  · rintro ⟨h1,h2⟩
    have e := Nat.mod_add_div z (2^w)
    simpa [low,high,h1,h2] using e.symm


theorem bitBajo {L P : Nat} (hl : L%2=1) (hp : P%2=0) :
    ((L-1) &&& P=0) ↔ L &&& P=0 := by
  let l := L/2
  let p := P/2
  have hL : 1+2*l=L := by dsimp [l]; omega
  have hM : 0+2*l=L-1 := by omega
  have hP : 0+2*p=P := by dsimp [p]; omega
  have a := separa 1 0 0 l p (by decide) (by decide)
  have b := separa 1 1 0 l p (by decide) (by decide)
  simp only [Nat.pow_one,hM,hP,hL,Nat.and_zero, true_and] at a b
  exact a.trans b.symm


def L (X J G A : Nat) := X+J*(G+J*A)
def P (Xb J c M : Nat) := Xb+J*(c+J*M)

theorem paridades {R J G : Nat} (hJ : 1<J) (geo : G*(R-1)=J-1)
    (pot : ∃ j : Nat, J=2^j) : J%2=0 ∧ G%2=1 ∧ R%2=0 := by
  obtain ⟨j, h⟩ := pot
  have jp : J%2=0 := by
    cases j with
    | zero => simp at h; omega
    | succ j => rw [h,Nat.pow_succ,Nat.mul_mod_left]
  have odd : G*(R-1)%2=1 := by rw [geo]; omega
  rw [Nat.mul_mod] at odd
  have hg : G%2≠0 := by
    intro hz
    rw [hz,Nat.zero_mul] at odd
    contradiction
  have hr : (R-1)%2≠0 := by
    intro hz
    rw [hz,Nat.mul_zero] at odd
    contradiction
  omega

/-- La primera conjunción es el rango de puerto_iff_par.
    El segundo miembro traduce su salida al empaquetado físico. -/
theorem interfaz {R W J G t u X Xb c K : Nat} (A M : Nat)
    (hr : 4≤R) (hk : K<R) (ki : K%2=1)
    (pt : 0<t) (pu : 0<u) (pg : 0<G)
    (pal : W=R*t) (alt : J=W*u) (geo : G*(R-1)=J-1)
    (hc : c<t) (sum : X+Xb=K*G) :
    let l := L X J G A
    let p := P Xb J c M
    (2≤l-1 ∧ 1<J ∧ J≤l) ∧
    ((p%2=0 ∧ (l-1) &&& p=0 ∧ ∃ j : Nat, J=2^j) ↔
      Xb%2=0 ∧ X &&& Xb=0 ∧ c &&& G=0 ∧ A &&& M=0 ∧ ∃ j : Nat, J=2^j) := by
  intro l p
  have tw := Nat.le_mul_of_pos_left t (show 0<R by omega)
  have rw := Nat.le_mul_of_pos_right R pt
  have wj := Nat.le_mul_of_pos_right W pu
  have jl : J≤l := by
    have := Nat.le_mul_of_pos_right J (show 0<G+J*A by omega)
    unfold l L
    omega
  have bd := Nat.mul_le_mul_right G (show K≤R-1 by omega)
  rw [Nat.mul_comm (R-1) G,geo] at bd
  have g := Nat.le_mul_of_pos_right G (show 0<R-1 by omega)
  rw [geo] at g
  have j1 : 1<J := by omega
  have get (pot : ∃ j : Nat, J=2^j) :
      p%2=Xb%2 ∧ (Xb%2=0 → l%2=1) ∧
      (l &&& p=0 ↔ X &&& Xb=0 ∧ c &&& G=0 ∧ A &&& M=0) := by
    obtain ⟨jp,gp,_⟩ := paridades j1 geo pot
    have odd : (X+Xb)%2=1 := by rw [sum,Nat.mul_mod,ki,gp]
    refine ⟨?_,?_,?_⟩
    · simp [p,P,Nat.add_mod,Nat.mul_mod,jp]
    · intro even
      have xp : X%2=1 := by omega
      simp [l,L,Nat.add_mod,Nat.mul_mod,jp,xp]
    · obtain ⟨j,hj⟩ := pot
      have xx : X<2^j := by omega
      have xb : Xb<2^j := by omega
      have gg : G<2^j := by omega
      have cc : c<2^j := by omega
      simp only [l,p,L,P,hj,separa j _ _ _ _ xx xb,separa j _ _ _ _ gg cc]
      rw [Nat.and_comm G c]
  refine ⟨⟨by omega,j1,jl⟩,?_⟩
  constructor
  · rintro ⟨hp,low,pot⟩
    obtain ⟨hp',hl,blocks⟩ := get pot
    have even := hp'.symm.trans hp
    obtain ⟨a,b,c⟩ := blocks.mp ((bitBajo (hl even) hp).mp low)
    exact ⟨even,a,b,c,pot⟩
  · rintro ⟨even,a,b,d,pot⟩
    obtain ⟨hp',hl,blocks⟩ := get pot
    have hp := hp'.trans even
    exact ⟨hp,(bitBajo (hl even) hp).mpr (blocks.mpr ⟨a,b,d⟩),pot⟩

theorem dato_par {R W J G t Xb d c Q : Nat} (hr : 4≤R)
    (hj : 1<J) (pal : W=R*t) (geo : G*(R-1)=J-1)
    (pot : ∃ j : Nat, J=2^j) (even : Xb%2=0)
    (res : Xb+d=W*Q+(R-2)*c) : d%2=0 := by
  obtain ⟨_,_,rp⟩ := paridades hj geo pot
  have rw : W%2=0 := by rw [pal,Nat.mul_mod,rp,Nat.zero_mul]
  have r2 : (R-2)%2=0 := by omega
  have h := congrArg (fun n : Nat => n%2) res
  change (Xb+d)%2=(W*Q+(R-2)*c)%2 at h
  rw [Nat.add_mod,Nat.add_mod (W*Q),Nat.mul_mod W,Nat.mul_mod (R-2),even,rw,r2] at h
  simpa using h

#print axioms interfaz
#print axioms dato_par
end Etapa15.Puerto
