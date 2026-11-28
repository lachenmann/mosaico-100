import Separacion

namespace H21.Transporte
open H11.Bloques H11.REGDigitos H11.Balance

theorem andBloques (k x y u v : Nat) (hx : x<2^k) (hy : y<2^k) :
    (x+2^k*u) &&& (y+2^k*v) = (x &&& y)+2^k*(u &&& v) := by
  let z := (x+2^k*u) &&& (y+2^k*v)
  have a : z % 2^k=x &&& y := by
    simp only [z,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  have b : z / 2^k=u &&& v := by
    simp only [z,←Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib]
    simp only [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.zero_add]
  exact (Nat.mod_add_div z (2^k)).symm.trans (by rw [a,b])

private theorem inclusiones (k I G : Nat) (hg : G<2^k) :
    I &&& (G+2^k*G)=I ↔ I%2^k &&& G=I%2^k ∧ I/2^k &&& G=I/2^k := by
  let W := 2^k
  have lo := Nat.mod_lt I (Nat.two_pow_pos k)
  have low : I%W &&& G < W := Nat.lt_of_le_of_lt Nat.and_le_left lo
  have eq := andBloques k (I%W) G (I/W) G lo hg
  change I%W+W*(I/W) &&& (G+W*G)=_ at eq
  rw [Nat.mod_add_div] at eq
  rw [eq]
  constructor
  · intro hh
    change (I%W &&& G)+W*(I/W &&& G)=I at hh
    have h₀ := congrArg (·%W) hh
    have h₁ := congrArg (·/W) hh
    change ((I%W &&& G)+W*(I/W &&& G))%W=I%W at h₀
    change ((I%W &&& G)+W*(I/W &&& G))/W=I/W at h₁
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low] at h₀
    rw [Nat.add_mul_div_left _ _ (show 0<W from Nat.two_pow_pos k),Nat.div_eq_of_lt low,Nat.zero_add] at h₁
    exact ⟨h₀,h₁⟩
  · rintro ⟨a,b⟩
    change I%W &&& G=I%W at a
    change I/W &&& G=I/W at b
    rw [a,b,Nat.mod_add_div]

private theorem geomEscalar (R a n : Nat) (hr : 0<R) (ha : a<R) :
    a*geometrica R n<R^n := by
  rw [←unidades,←packEscalar]
  apply rangoPack _ _ _ hr
  intro i hi
  simpa using ha

private theorem corteBin (k c m t : Nat) (hm : m<2^k) :
    c &&& (m+2^k*t)=0 ↔ c%2^k &&& m=0 ∧ c/2^k &&& t=0 := by
  have h := separa k (c%2^k) m (c/2^k) t (Nat.mod_lt c (Nat.two_pow_pos _)) hm
  rwa [Nat.mod_add_div] at h

theorem costura (d n c : Nat) :
    let R := 2^(d+1)
    let H := 2^d
    let K := R^n
    let W := R^(n+1)
    let G := geometrica R (n+1)
    c &&& (H*((1+W)*G)+(H-1)*K)=0 ↔
      c%W<K ∧ c%W &&& (H*G)=0 ∧ c/W &&& (H*G)=0 := by
  let R := 2^(d+1)
  let H := 2^d
  let K := R^n
  let W := R^(n+1)
  let G := geometrica R (n+1)
  let m := H*geometrica R n
  have hp : 0<H := Nat.two_pow_pos _
  have rel : R=H+H := by simp [R,H,Nat.pow_succ,Nat.mul_two]
  have rk : W=R*K := by simp [W,K,Nat.pow_succ,Nat.mul_comm]
  have pk : K=2^((d+1)*n) := (Nat.pow_mul ..).symm
  have pw : W=2^((d+1)*(n+1)) := (Nat.pow_mul ..).symm
  have km : m<K := geomEscalar R H n (by omega) (by omega)
  have hg : H*G=m+K*H := by
    simp only [G,franja,Nat.mul_add,m,K,Nat.mul_comm H (R^n)]
  have rc : H+(H-1)=R-1 := by omega
  have hg' : H*G+(H-1)*K=m+K*(R-1) := by rw [hg,←rc,Nat.mul_add]; ac_rfl
  have lim : m+K*(R-1)<W := by
    have z : K*(R-1)+K=W := by
      rw [←Nat.mul_succ,show (R-1).succ=R by omega,rk,Nat.mul_comm]
    omega
  have f : H*((1+W)*G)+(H-1)*K=(m+K*(R-1))+W*(H*G) := by
    rw [←hg',Nat.add_mul,Nat.one_mul,Nat.mul_add]
    ac_rfl
  have des : c &&& ((m+K*(R-1))+W*(H*G))=0 ↔
      c%W &&& (m+K*(R-1))=0 ∧ c/W &&& (H*G)=0 := by
    rw [pw]
    exact corteBin _ _ _ _ (pw ▸ lim)
  let u := c%W
  have wp : 0<W := by rw [pw]; exact Nat.two_pow_pos _
  have kp : 0<K := by rw [pk]; exact Nat.two_pow_pos _
  have ur : u/K<R := (Nat.div_lt_iff_lt_mul kp).mpr (rk ▸ Nat.mod_lt c wp)
  have hsplit (t : Nat) :
      u &&& (m+K*t)=0 ↔ u%K &&& m=0 ∧ u/K &&& t=0 := by
    rw [pk]
    exact corteBin _ _ _ _ (pk ▸ km)
  have mask : u/K &&& (R-1)=u/K := Nat.and_two_pow_sub_one_of_lt_two_pow ur
  change c &&& (H*((1+W)*G)+(H-1)*K)=0 ↔ u<K ∧ u &&& (H*G)=0 ∧ c/W &&& (H*G)=0
  rw [f,des]
  change (u &&& (m+K*(R-1))=0 ∧ _) ↔ _
  rw [hsplit,mask]
  constructor
  · rintro ⟨⟨lo,hi⟩,rest⟩
    refine ⟨(Nat.div_eq_zero_iff_lt kp).mp hi,?_,rest⟩
    rw [hg,hsplit,hi]; simp [lo]
  · rintro ⟨small,low,hi⟩
    rw [hg,hsplit] at low
    exact ⟨⟨low.1,Nat.div_eq_of_lt small⟩,hi⟩

/-- Las dos pruebas de bits sobre un único transporte recuperan exactamente los dos
registros, y todo par de palabras admisible proporciona un transporte con costura. -/
theorem conjunta (d n e p I : Nat) (hd : 0<d) (he : e<2^(d+1)) (hp : p<2^(d+1)) :
    let R := 2^(d+1)
    let w := n+1
    let W := R^w
    let G := geometrica R w
    let G₂ := (1+W)*G
    (I &&& G₂=I ∧ ∃ c : Nat, I=e+W*p+(R-2)*c ∧
      c &&& (2^d*G₂+(2^d-1)*R^n)=0) ↔
    ∃ f g : Nat → Nat, (∀ i, i<w → f i≤1) ∧ (∀ i, i<w → g i≤1) ∧
      I=pack R w f+W*pack R w g ∧ e=pack 2 w f ∧ p=pack 2 w g := by
  let R := 2^(d+1)
  let w := n+1
  let K := R^n
  let W := R^w
  let G := geometrica R w
  let F := 2^d*((1+W)*G)+(2^d-1)*K
  have rhi : 4≤R := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤d+1 by omega)
  have pos : 0<R := by omega
  have kr : W=R*K := by simp [W,w,K,Nat.pow_succ,Nat.mul_comm]
  have pw : W=2^((d+1)*w) := (Nat.pow_mul ..).symm
  have wp : 0<W := Nat.pow_pos pos
  have hg : G<W := by simpa [G,W] using geomEscalar R 1 w pos (by omega)
  have cols : I &&& ((1+W)*G)=I ↔ I%W &&& G=I%W ∧ I/W &&& G=I/W := by
    rw [Nat.add_mul,Nat.one_mul,pw]
    exact inclusiones _ _ _ (pw ▸ hg)
  have seam := costura d n
  change (I &&& ((1+W)*G)=I ∧ ∃ c, I=e+W*p+(R-2)*c ∧ c &&& F=0) ↔ _
  constructor
  · rintro ⟨ic,c,eq,guard⟩
    obtain ⟨corta,guard0,guard1⟩ := (seam c).mp guard
    obtain ⟨inc0,inc1⟩ := cols.mp ic
    obtain ⟨lo,hi⟩ := H2.D.separa R W K e p I c kr wp he corta eq
    obtain ⟨f,bf,ef,ev⟩ := (H2.A2.guardaTransporte d w e (I%W) hd he).mp
      ⟨inc0,c%W,lo,guard0⟩
    obtain ⟨g,bg,pg,pv⟩ := (H2.A2.guardaTransporte d w p (I/W) hd hp).mp
      ⟨inc1,c/W,hi,guard1⟩
    exact ⟨f,g,bf,bg,by rw [←ef,←pg,Nat.mod_add_div],ev,pv⟩
  · rintro ⟨f,g,bf,bg,encoding,ev,pv⟩
    let E := pack R w f
    let P := pack R w g
    obtain ⟨ie,u,eqe,gu⟩ := (H2.A2.guardaTransporte d w e E hd he).mpr ⟨f,bf,rfl,ev⟩
    obtain ⟨ip,v,eqp,gv⟩ := (H2.A2.guardaTransporte d w p P hd hp).mpr ⟨g,bg,rfl,pv⟩
    have le : E≤G := ie ▸ Nat.and_le_right
    have eLim : E<W := by omega
    have cLim : u<K := by
      have gn : geometrica R n<K := by simpa [K] using geomEscalar R 1 n pos (by omega)
      have gg : G=geometrica R n+K := franja R n
      have z := Nat.mul_le_mul_right u (show 2≤R-2 by omega)
      change E=e+(R-2)*u at eqe
      omega
    have kLim : K≤W := by rw [kr]; exact Nat.le_mul_of_pos_left K pos
    have low (x y : Nat) (h : x<W) : (x+W*y)%W=x ∧ (x+W*y)/W=y := by
      simp [Nat.add_mul_div_left _ _ wp,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    have ii : I=E+W*P := encoding
    obtain ⟨i0,i1⟩ := low E P eLim
    obtain ⟨c0,c1⟩ := low u v (by omega)
    refine ⟨cols.mpr (by rw [ii,i0,i1]; exact ⟨ie,ip⟩),u+W*v,?_,?_⟩
    · exact ii.trans (H2.D.junta R W e p E P u v eqe eqp)
    · apply (seam _).mpr
      change (u+W*v)%W<K ∧ (u+W*v)%W &&& (2^d*G)=0 ∧ (u+W*v)/W &&& (2^d*G)=0
      rw [c0,c1]; exact ⟨cLim,gu,gv⟩

#print axioms costura
#print axioms conjunta
end H21.Transporte
