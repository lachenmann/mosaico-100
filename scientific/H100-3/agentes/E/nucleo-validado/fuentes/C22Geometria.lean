import Marco
namespace H22.Geometria
open H11.Calendario

theorem calendario (R W V J t u v Gw G S : Nat) (r4 : 4≤R) (tp : 0<t) (up : 0<u) (vp : 0<v)
    (wt : W=R*t) (defV : V=W*(W+v)) (ju : J=V*u)
    (gw : Gw*(R-1)=W-1) (gj : G*(R-1)=J-1) (sv : S*(W-1)=V-1)
    (pot : ∃ j, J=2^j) :
    ∃ d w k N, 2≤d ∧ 0<w ∧ 3≤k ∧ w*k≤N ∧ R=2^d ∧ W=R^w ∧ V=W^k ∧ J=R^N := by
  obtain ⟨j,jh⟩ := pot
  have wp : 0<W := wt ▸ Nat.mul_pos (by omega) tp
  have wr := Nat.le_of_dvd wp (show R∣W from ⟨t,wt⟩)
  have wu : 0<W+v := by omega
  have vv : 0<V := defV ▸ Nat.mul_pos wp wu
  have jp : 0<J := ju ▸ Nat.mul_pos vv up
  have jbig := Nat.le_of_dvd jp (show V∣J from ⟨u,ju⟩)
  have masterV : 2^j=V*u := jh ▸ ju
  have masterW : 2^j=W*((W+v)*u) := by rw [←jh,ju,defV,Nat.mul_assoc]
  have jt : J=R*(t*((W+v)*u)) := by rw [ju,defV,wt]; simp [Nat.mul_assoc]
  obtain ⟨d,w,dd,ww,rr,ww',_⟩ := calendarioReal R W t Gw _ j r4 tp wt gw masterW
  obtain ⟨_,k,_,kk,_,vk,_⟩ := calendarioReal W V (W+v) S _ j (by omega) wu defV sv masterV
  have qq : 0<t*((W+v)*u) := Nat.mul_pos tp (Nat.mul_pos wu up)
  obtain ⟨_,N,_,_,_,jN,_⟩ := calendarioReal R J _ G 1 j r4 qq jt gj (by simp [jh])
  have big : W^2<V := by rw [Nat.pow_succ,Nat.pow_one,defV]; exact Nat.mul_lt_mul_of_pos_left (by omega) wp
  have k3 : 3≤k := by
    by_cases le : 3≤k
    · exact le
    have hk := Nat.pow_le_pow_right wp (show k≤2 by omega)
    omega
  have nv : R^(w*k)≤R^N := by simpa only [Nat.pow_mul,←ww',←vk,←jN] using jbig
  have wn : w*k≤N := by
    by_cases wl : w*k≤N
    · exact wl
    have gt := Nat.pow_lt_pow_right (show 1<R by omega) (show N<w*k by omega)
    omega
  exact ⟨d,w,k,N,dd,ww,k3,wn,rr,ww',vk,jN⟩

def horner (J A I c X : Nat) := X+J*(c+J*(I+J*A))

theorem cubreL {J A I c X : Nat} (j : 0<J) (a : 0<A) : J≤horner J A I c X := by
  have base : J≤J*A := by simpa using Nat.mul_le_mul_left J a
  have m1 : 1≤I+J*A := by omega
  have b1 : J≤J*(I+J*A) := by simpa using Nat.mul_le_mul_left J m1
  have m2 : 1≤c+J*(I+J*A) := by omega
  have b2 : J≤J*(c+J*(I+J*A)) := by simpa using Nat.mul_le_mul_left J m2
  unfold horner
  omega

theorem cubreLSig {J A I c X : Nat} (j : 0<J) (a : 0<A) : J≤horner J A I c X+1 :=
  Nat.le_trans (cubreL j a) (Nat.le_succ _)

#print axioms calendario
#print axioms cubreLSig
end H22.Geometria
