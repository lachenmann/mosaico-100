import B2Corte

namespace H100.H2B

open H100.B4 H100.EXP01

def Redondea (B P V : Int) : Prop :=
  ∃ s lo hi : Int, 0<s ∧ 0<lo ∧ 0<hi ∧
    lo=V-2*(B*P-V*(2*s-1)) ∧ hi=V+2*(B*P-V*(2*s-1))

theorem unico_proximo (V H q r : Int) (hV : 0<V)
    (hq : -V<2*(H-V*q) ∧ 2*(H-V*q)<V)
    (hr : -V<2*(H-V*r) ∧ 2*(H-V*r)<V) : q=r := by
  by_cases hl : q<r
  · have h := Int.mul_le_mul_of_nonneg_left (show q+1≤r by omega) (Int.le_of_lt hV)
    grind
  by_cases hg : r<q
  · have h := Int.mul_le_mul_of_nonneg_left (show r+1≤q by omega) (Int.le_of_lt hV)
    grind
  omega

theorem escala (B P u q : Int) (hb : 0<B) (h : -u<2*(P-u*q) ∧ 2*(P-u*q)<u) :
    -(u*B)<2*(B*P-(u*B)*q) ∧ 2*(B*P-(u*B)*q)<u*B := by
  have hlo := Int.mul_lt_mul_of_pos_left h.1 hb
  have hhi := Int.mul_lt_mul_of_pos_left h.2 hb
  grind

theorem redondea_iff (t : Int) (a b : Nat) (ht : 0<t)
    (grande : 4*(2:Int)^(a+2*b) ≤ 2*t) :
    Redondea (2*t) (F (2*t) (a+2*b)) ((2*t)^(a+1)) ↔ a &&& b = 0 := by
  let B := 2*t
  let P := F B (a+2*b)
  let q := corte B (a+2*b) a
  let V := B^(a+1)
  have hB : 0<B := by dsimp [B]; omega
  have hV : 0<V := Int.pow_pos hB
  have bit : q%2=1 ↔ a &&& b=0 := by
    dsimp [q,B]
    rw [corte_paridad,← mascara,← paridad]
    omega
  have hr : -V<2*(B*P-V*q) ∧ 2*(B*P-V*q)<V := by
    dsimp only [V]
    rw [Int.pow_succ]
    exact escala B P (B^a) q hB (redondeo B hB (a+2*b) a grande)
  have hh := principal B hB (a+2*b) grande
  have hg := Int.pow_pos (m:=a+2*b) hB
  have hP : 0<P := by dsimp [P]; omega
  have hp := Int.mul_pos hB hP
  change Redondea B P V ↔ _
  constructor
  · rintro ⟨s,l,h,hs,hlo,hhi,eqlo,eqhi⟩
    have hq := unico_proximo V (B*P) (2*s-1) q hV (by grind) hr
    exact bit.mp (by omega)
  · intro h
    have hq := bit.mpr h
    have qpos : 0<q := by
      apply Classical.byContradiction
      intro hneg
      have hpq := Int.mul_le_mul_of_nonneg_left (show q≤ -1 by omega) (Int.le_of_lt hV)
      grind
    let s := (q+1)/2
    have es : 2*s-1=q := by dsimp [s]; omega
    refine ⟨s,V-2*(B*P-V*q),V+2*(B*P-V*q),by omega,by omega,by omega,?_,?_⟩ <;> rw [es]

theorem pot_mono (B : Int) (hB : 1≤B) (a n : Nat) (hn : a≤n) : B^a ≤ B^n := by
  induction n with
  | zero =>
    have : a=0 := by omega
    simp [this]
  | succ k ih =>
    by_cases h : a=k+1
    · simp [h]
    have hk := ih (by omega)
    have hp := Int.pow_pos (m:=k) (show 0<B by omega)
    have hbig := Int.mul_le_mul_of_nonneg_left hB (Int.le_of_lt hp)
    rw [Int.pow_succ]
    grind

theorem lugar (t P w y V : Int) (a b : Nat)
    (ht : 2≤t) (hbig : 4*(2:Int)^(a+2*b)≤2*t) (hP : 0<P)
    (hp : P=F (2*t) (a+2*b)) (ha : ((a+1:Nat):Int)≤P+2*t)
    (hw : 0<w) (hy : 0<y) (cert : Indice27 (P+2*t) (a+1) w y) :
    PuertoResto (w-P*y) ((2*t)*((P+2*t)+P)-1) V ↔ V=(2*t)^(a+1) := by
  let B := 2*t
  let A := P+B
  have hB : 0<B := by dsimp [B]; omega
  have hA : 2≤A := by dsimp [A,B]; omega
  have hs := principal B hB (a+2*b) hbig
  have hpow := pot_mono B (by omega) a (a+2*b) (by omega)
  have hm := Int.mul_lt_mul_of_pos_right (show B^a < 2*P by dsimp [B] at *; omega) hB
  have hBB := Int.mul_pos hB hB
  have hmod : M A B=B*(A+P)-1 := by unfold M; dsimp [A]; grind
  have hmodbig : B^(a+1)<M A B := by rw [hmod,Int.pow_succ]; dsimp [A]; grind
  obtain ⟨hX,hY⟩ := indice27_correcto A w y (a+1) hA ha hw hy (by omega) cert
  have hv : R A B (a+1)=w-P*y := by rw [R,hX,hY]; dsimp [A]; grind
  change PuertoResto (w-P*y) (B*(A+P)-1) V ↔ _
  rw [←hmod,←hv]
  exact puerto_iff A B V (a+1) (Int.pow_pos hB) hmodbig

def Puertas92 (a b : Nat) (O : Int) : Prop :=
  let m := a+2*b+1
  let n := a+1
  ∃ t v h w P W y V : Int,
    Guarda m t v h ∧ 0<w ∧ 0<P ∧ 0<W ∧ 0<y ∧
    Nonempty (Indice27 t m w P) ∧ Nonempty (Indice27 (P+2*t) n W y) ∧
    PuertoResto (W-P*y) ((2*t)*((P+2*t)+P)-1) V ∧
    Redondea (2*t) P V ∧ PuertoResto (w+(2-t)*P) (4*t-5) O

theorem puertas92_iff (a b : Nat) (O : Int) :
    Puertas92 a b O ↔ a &&& b=0 ∧ O=(2:Int)^(a+2*b+1) := by
  let m := a+2*b+1
  have hm : 0<m := by dsimp [m]; omega
  constructor
  · rintro ⟨t,v,h,w,P,W,y,V,g,hw,hP,hW,hy,⟨i1⟩,⟨i2⟩,resto,red,cal⟩
    obtain ⟨htpow,htm⟩ := guarda_correcta m hm t v h g
    have ht : 2≤t := by omega
    have hbig : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
    obtain ⟨_,hY⟩ := indice27_correcto t w P m ht (by omega) hw hP hm i1
    have hp : P=F (2*t) (a+2*b) := hY.symm.trans (forbit t (a+2*b)).symm
    have hA : ((a+1:Nat):Int)≤P+2*t := by dsimp [m] at htm; omega
    have hV := (lugar t P W y V a b ht hbig hP hp hA hW hy i2).mp resto
    rw [hV,hp] at red
    exact ⟨(redondea_iff t a b (by omega) hbig).mp red,
      (calendario m hm t v h w P O g hw hP i1).mp cal⟩
  · rintro ⟨hdis,rfl⟩
    obtain ⟨t,v,h,g⟩ := guarda_completa m hm
    obtain ⟨htpow,htm⟩ := guarda_correcta m hm t v h g
    have ht : 2≤t := by omega
    have hbig : 4*(2:Int)^(a+2*b)≤2*t := by dsimp [m] at htpow; rw [Int.pow_succ] at htpow; omega
    let w := X t m
    let P := Y t m
    let A := P+2*t
    let W := X A (a+1)
    let y := Y A (a+1)
    have hp := crecimiento t ht m
    have hP : 0<P := by dsimp [P]; omega
    have hA : 2≤A := by dsimp [A]; omega
    have hnA : ((a+1:Nat):Int)≤A := by dsimp [A]; dsimp [m] at htm; omega
    have hp2 := crecimiento A hA (a+1)
    have hy : 0<y := by dsimp [y]; omega
    obtain ⟨i1⟩ := indice27_completo t m ht hm
    obtain ⟨i2⟩ := indice27_completo A (a+1) hA (by omega)
    have he : P=F (2*t) (a+2*b) := (forbit t (a+2*b)).symm
    let V := (2*t)^(a+1)
    have hV := (lugar t P W y V a b ht hbig hP he hnA hp2.1 hy i2).mpr rfl
    have hred := (redondea_iff t a b (by omega) hbig).mpr hdis
    rw [←he] at hred
    exact ⟨t,v,h,w,P,W,y,V,g,hp.1,hP,hp2.1,hy,⟨i1⟩,⟨i2⟩,hV,hred,
      (calendario m hm t v h w P _ g hp.1 hP i1).mpr rfl⟩

#print axioms redondea_iff
#print axioms lugar
#print axioms puertas92_iff

end H100.H2B
