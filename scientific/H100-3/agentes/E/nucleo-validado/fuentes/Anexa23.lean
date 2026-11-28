import Semilla23

namespace H23.Semilla
open H2.FichasE H22.Pistas.Campos H22.Pistas.Celdas
set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

theorem dosFilas {w N j} (r : Raster0 w N j) : w+w≤N := by
  have hw := r.ancho
  have hn := r.alto
  by_cases bajo : N-w<w
  · have z := r.finV
    simp [fichaNueva,inicial r bajo,semilla] at z
  · omega

theorem anteponeFila {w N : Nat} {f k : Nat → Nat} (ix : ∀ i<N,k i<1287)
    (r : Raster w N f (fun i=>ficha (k i))) (bit : ∀ i<w,f i≤1) :
    ∃ K, ∃ j : Nat → Nat, Raster0 w (w+K) j ∧ (∀ i<w,j i=f i) := by
  have hw := r.ancho
  have hn := r.alto
  let T (i : Nat) := ficha (k i)
  obtain ⟨K,cap,ant,fin⟩ := primerCorte (fun i => w≤i ∧ (T i).norte<2) N
  have wk : w≤K := by rcases fin with eq|hh <;> omega
  have normal (i : Nat) (il : w≤i) (hi : i<K) : 2≤(T i).norte := by
    have h := ant i hi
    exact Nat.le_of_not_gt (fun h' => h ⟨il,h'⟩)
  have teo (i : Nat) (hi : i<w) : (T i).norte=f i := by
    simpa only [if_pos hi,T] using r.vertical i (by omega)
  have finVertical : (T (K-w)).sur=0 := by
    rcases fin with eq|hh
    · simpa [T,eq] using r.finV
    · by_cases e : K=N
      · simpa [T,e] using r.finV
      · have kk := r.vertical K (by omega)
        rw [if_neg (show ¬K<w by omega)] at kk
        have zz := (perfil (ix (K-w) (by omega))).2.2.1
        change (T K).norte=(T (K-w)).sur at kk
        change (T (K-w)).sur≠1 at zz
        omega
  have finHorizontal : (T (K-1)).este=0 := by
    rcases fin with eq|hh
    · simpa [T,eq] using r.finH
    · by_cases e : K=N
      · simpa [T,e] using r.finH
      · have kk := r.horizontal K (by omega)
        rw [if_neg (show K≠0 by omega)] at kk
        change (T K).oeste=(T (K-1)).este at kk
        have ww : w<K := by
          by_cases eq : w=K
          · have t0 := teo 0 hw
            have h0 := bit 0 hw
            have su := (perfil (ix 0 (by omega))).2.2.2.2.2 (show (T 0).norte<2 by omega)
            have c := finVertical
            rw [←eq,Nat.sub_self] at c
            change 2≤(T 0).sur at su
            omega
          · omega
        have cp := (perfil (ix (K-1) (by omega))).2.2.2.2.1
          (normal (K-1) (by omega) (by omega))
        have ob := (perfil (ix K (by omega))).2.2.2.1 hh.2
        change (T (K-1)).este≤124 at cp
        change (T K).oeste=0 ∨ 125≤(T K).oeste at ob
        omega
  let j (i : Nat) := if i<w then f i else k (i-w)+2
  have pri (i : Nat) (hi : i<w) : fichaNueva (j i)=semilla (f i) := by
    simp [j,hi,fichaNueva,show f i<2 by have := bit i hi; omega]
  have pos (i : Nat) : fichaNueva (j (w+i))=nuevaDe (T i) := by
    simp [j,fichaNueva,T,show ¬w+i<w by omega,show ¬k i+2<2 by omega]
  refine ⟨K,j,⟨hw,by omega,?_,?_,?_,?_,?_⟩,fun i hi => by simp [j,hi]⟩
  · intro i hi
    by_cases iw : i<w
    · simp [j,iw]; have := bit i iw; omega
    · have h := ix (i-w) (by omega)
      simp [j,iw]; omega
  · intro i hi
    by_cases iw : i<w
    · rw [pri i iw]
      by_cases z : i=0
      · simp [z,semilla]
      · rw [if_neg z,pri (i-1) (by omega)]
        rfl
    · let a := i-w
      have ia : i=w+a := by dsimp [a]; omega
      rw [ia,pos a,if_neg (show w+a≠0 by omega)]
      have hor := r.horizontal a (by omega)
      by_cases az : a=0
      · rw [az,Nat.add_zero,pri (w-1) (by omega)]
        simpa [az,nuevaDe,semilla,T] using hor
      · rw [show w+a-1=w+(a-1) by omega,pos (a-1)]
        simpa only [if_neg az,nuevaDe,T] using hor
  · intro i hi
    by_cases iw : i<w
    · simp only [pri i iw,if_pos iw,semilla]
    · let a := i-w
      have ia : i=w+a := by dsimp [a]; omega
      rw [ia,pos a,if_neg (show ¬w+a<w by omega),Nat.add_sub_cancel_left]
      change marca (T a).norte=(fichaNueva (j a)).sur
      by_cases aw : a<w
      · rw [teo a aw,pri a aw]
        simp [marca,semilla,show f a<2 by have := bit a aw; omega]
      · have hi' : a<K := by omega
        rw [show a=w+(a-w) by omega,pos (a-w),show w+(a-w)=a by omega]
        have ve := r.vertical a (by omega)
        rw [if_neg aw] at ve
        simpa [marca,show ¬(T a).norte<2 by have := normal a (by omega) hi'; omega,T,nuevaDe]
          using ve
  · rw [show w+K-1=w+(K-1) by omega,pos]
    exact finHorizontal
  · rw [Nat.add_sub_cancel_left,show K=w+(K-w) by omega,pos (K-w)]
    exact finVertical

#print axioms anteponeFila
end H23.Semilla
