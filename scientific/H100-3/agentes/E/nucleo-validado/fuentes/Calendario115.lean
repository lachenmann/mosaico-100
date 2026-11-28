import C22Geometria

namespace H22.Geometria115
open H11.Calendario

private theorem geometrica {B V Q d v : Nat} (hB : 4≤B) (vb : B≤V)
    (hb : B=2^d) (hv : V=2^v) (g : Q*(B-1)=V-1) : ∃ k, 0<k ∧ V=B^k := by
  have er : V=1+(B-1)*Q := by rw [Nat.mul_comm,g]; omega
  have modv : 2^v%(B-1)=1 := by
    rw [←hv,er,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k,hk⟩ := periodo B d v hb hB modv
  have vk : V=B^k := by rw [hv,hk,Nat.pow_mul,←hb]
  have kp : 0<k := by
    cases k with
    | zero => simp at vk; omega
    | succ => omega
  exact ⟨k,kp,vk⟩

theorem calendario (R H W V J s u Gw G S : Nat) (r4 : 4≤R) (rh : R=2*H)
    (sp : 0<s) (up : 0<u) (gp : 0<Gw) (vp : 0<S) (ws : W=H*s)
    (ju : J=V*(W*u)) (gw : Gw*(R-1)=W-1) (gj : G*(R-1)=J-1)
    (sv : S*(W-1)=V-1) (pot : ∃ j,J=2^j) :
    ∃ d w k N, 2≤d ∧ 0<w ∧ 0<k ∧ (k+1)*w≤N ∧ R=2^d ∧ W=R^w ∧
      V=W^k ∧ J=R^N ∧ W*W≤J := by
  obtain ⟨j,jh⟩ := pot
  have rw' := Nat.le_mul_of_pos_left (R-1) gp
  rw [gw] at rw'
  have rwle : R≤W := by omega
  have wv' := Nat.le_mul_of_pos_left (W-1) vp
  rw [sv] at wv'
  have wv : W≤V := by omega
  have vwj := Nat.le_mul_of_pos_right (V*W) up
  rw [Nat.mul_assoc,←ju] at vwj
  have ww := Nat.mul_le_mul_right W wv
  have jj := Nat.le_mul_of_pos_right V (show 0<W by omega)
  have masterW : W*(V*u)=2^j := by rw [←jh,ju]; ac_rfl
  have masterH : H*(s*(V*u))=2^j := by rw [←Nat.mul_assoc,←ws,masterW]
  obtain ⟨dh,hdh⟩ := factorDeDos _ _ _ masterH
  obtain ⟨dw,hdw⟩ := factorDeDos _ _ _ masterW
  obtain ⟨dv,hdv⟩ := factorDeDos _ _ _ (ju.symm.trans jh)
  have rr : R=2^(dh+1) := by rw [rh,hdh,Nat.pow_succ,Nat.mul_comm]
  have dd : 2≤dh+1 := by
    by_cases h0 : dh=0
    · simp [h0] at rr; omega
    · omega
  obtain ⟨w,wp,wr⟩ := geometrica r4 rwle rr hdw gw
  obtain ⟨k,kp,kw⟩ := geometrica (by omega) wv hdw hdv sv
  obtain ⟨N,_,nr⟩ := geometrica r4 (by omega) rr jh gj
  have ff : R^((k+1)*w)≤R^N := by
    rw [Nat.mul_comm (k+1) w,Nat.pow_mul,←wr,Nat.pow_succ,←kw,←nr]
    exact vwj
  have kn : (k+1)*w≤N := by
    by_cases l : (k+1)*w≤N
    · exact l
    · have := Nat.pow_lt_pow_right (show 1<R by omega) (show N<(k+1)*w by omega)
      omega
  exact ⟨dh+1,w,k,N,dd,wp,kp,kn,rr,wr,kw,nr,by omega⟩

#print axioms calendario
end H22.Geometria115
