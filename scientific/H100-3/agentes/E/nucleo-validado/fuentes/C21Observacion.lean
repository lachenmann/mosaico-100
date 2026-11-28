import C21Producto

namespace H21.Producto
open H11.Balance H11.REGDigitos H2.Campos
set_option maxHeartbeats 2000000

theorem andEmpaqueta (r t A : Nat) (f g : Nat → Nat)
    (hf : ∀ i<t, f i<2^r) (hg : ∀ i<t, g i<2^r)
    (ha : A<(2^r)^t) :
    A &&& pack (2^r) t f=pack (2^r) t g ↔
      ∀ i<t, digito (2^r) A i &&& f i = g i := by
  have hr := Nat.two_pow_pos r
  let K := pack (2^r) t f
  have hc : A &&& K < (2^r)^t := Nat.lt_of_le_of_lt Nat.and_le_left ha
  have he := reconstruye (2^r) t (A &&& K) hr hc
  change A &&& K=_ ↔ _
  rw [←he,inyecta _ _ hr (digito (2^r) (A &&& K)) g (fun _ _ => Nat.mod_lt _ hr) hg]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
  rw [cifraAnd,show digito (2^r) K i=f i from cifraPack _ _ _ hr hf i hi]

def perfil (q a b c i : Nat) := (if i=q-1 then a else 0)+
  (if i=3*q-1 then b else 0)+(if i=5*q-1 then c else 0)

def tres (D q a b c : Nat) := a*D^(q-1)+b*D^(3*q-1)+c*D^(5*q-1)

theorem seriePerfil (D q a b c : Nat) (hq : 0<q) :
    pack D (6*q) (perfil q a b c)=tres D q a b c := by
  unfold perfil tres
  rw [suma,suma,monomio _ _ _ _ (by omega),monomio _ _ _ _ (by omega),
      monomio _ _ _ _ (by omega)]

theorem limitePerfil (D q a b c : Nat) (hq : 0<q)
    (ha : a<D) (hb : b<D) (hc : c<D) (i : Nat) : perfil q a b c i<D := by
  unfold perfil
  split <;> split <;> split <;> omega

theorem tresMenor (D q a b c : Nat) (hq : 0<q)
    (ha : a<D) (hb : b<D) (hc : c<D) : tres D q a b c<D^(6*q) := by
  rw [←seriePerfil _ _ _ _ _ hq]
  exact rangoPack _ _ _ (by omega) (fun i _ => limitePerfil _ _ _ _ _ hq ha hb hc i)

theorem miraTres (d q P a b c : Nat) (hq : 0<q)
    (ha : a<2^d) (hb : b<2^d) (hc : c<2^d) (hp : P<(2^d)^(6*q)) :
    P &&& tres (2^d) q (2^d-1) (2^d-1) (2^d-1)=tres (2^d) q a b c ↔
    digito (2^d) P (q-1)=a ∧ digito (2^d) P (3*q-1)=b ∧ digito (2^d) P (5*q-1)=c := by
  have hD := Nat.two_pow_pos d
  have hm : 2^d-1<2^d := by omega
  rw [←seriePerfil _ _ _ _ _ hq,←seriePerfil _ _ _ _ _ hq,
      andEmpaqueta _ _ _ _ _ (fun i _ => limitePerfil _ _ _ _ _ hq hm hm hm i)
        (fun i _ => limitePerfil _ _ _ _ _ hq ha hb hc i) hp]
  have full (i : Nat) :
      digito (2^d) P i &&& (2^d-1)=digito (2^d) P i :=
    Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.mod_lt _ hD)
  have h01 : q-1≠3*q-1 := by omega
  have h02 : q-1≠5*q-1 := by omega
  have h12 : 3*q-1≠5*q-1 := by omega
  constructor
  · intro h
    exact ⟨by simpa [perfil,h01,h02,full] using h (q-1) (by omega),
      by simpa [perfil,h01.symm,h12,full] using h (3*q-1) (by omega),
      by simpa [perfil,h02.symm,h12.symm,full] using h (5*q-1) (by omega)⟩
  · rintro ⟨x,y,z⟩ i _
    by_cases i0 : i=q-1
    · subst i; simp [perfil,h01,h02,x,Nat.mod_eq_of_lt ha]
    by_cases i1 : i=3*q-1
    · subst i; simp [perfil,h01.symm,h12,y,Nat.mod_eq_of_lt hb]
    by_cases i2 : i=5*q-1
    · subst i; simp [perfil,h02.symm,h12.symm,z,Nat.mod_eq_of_lt hc]
    simp [perfil,i0,i1,i2]

/-- Los objetivos incluyen la fila extra situada debajo del rectángulo. -/
def Objetivos (N b M : Nat) (o e n s : Nat → Nat) (sel : Nat → List Nat) (top : Nat → Nat) :=
  ∀ i, i<N+b →
    let x := ventana 0 N sel i
    let y := ventana 1 N sel i
    let z := ventana b N sel i
    x.length=(if i<N then 1 else 0) ∧
    (x.map o).sum+(y.map e).sum=(if i<N then M else 0) ∧
    (x.map n).sum+(z.map s).sum+ventana 0 b top i=(if i<N then M else 0)

theorem observaProducto (d r q M N b : Nat) (hb : 0<b)
    (o e n s : Nat → Nat) (sel : Nat → List Nat) (top : Nat → Nat)
    (hl : Limites q M o e n s) (hs : ∀ i<N, Indices q (sel i)) (ht : ∀ i<b,top i≤M)
    (hd : 5*(q*M)+M<2^d) (hr : (2^d)^(6*q)≤2^r) :
    let D := 2^d
    let R := 2^r
    let X := pack R N (fun i => eleccion D (sel i))
    let C := col D q (q-1) (fun _ => 1)+col D q (3*q-1) o+col D q (5*q-1) n+
       R*col D q (3*q-1) e+R^b*col D q (5*q-1) s
    let Ko := tres D q (D-1) (D-1) (D-1)
    let Kt := tres D q 1 M M
    let Y := X*C+D^(5*q-1)*pack R b top
    Y &&& (Ko*H11.Bloques.geometrica R (N+b))=Kt*H11.Bloques.geometrica R N ↔
      Objetivos N b M o e n s sel top := by
  dsimp only
  let D := 2^d
  let R := 2^r
  let ko := tres D q (D-1) (D-1) (D-1)
  let kt := tres D q 1 M M
  let P := montada D q N b o e n s sel top
  have hq := hl.positivos.1
  have hm := hl.positivos.2
  have hM : M<D := by omega
  have h1 : 1<D := by omega
  have lm : D-1<D := by omega
  have hk : ko<R := Nat.lt_of_lt_of_le (tresMenor _ _ _ _ _ hq lm lm lm) hr
  have hkt : kt<R := Nat.lt_of_lt_of_le (tresMenor _ _ _ _ _ hq h1 hM hM) hr
  have v (a i : Nat) : Indices q (ventana a N sel i) := by
    unfold ventana; split
    · rename_i h; exact hs _ (by omega)
    · change Indices q []; exact ⟨by simp,by simp⟩
  have tu (i : Nat) : ventana 0 b top i≤M := by
    unfold ventana; split
    · rename_i h; exact ht _ (by omega)
    · exact Nat.zero_le _
  have localData (i : Nat) := camposSitio D q M (D^(6*q)) o e n s _ _ _ _
      hl (v 0 i) (v 1 i) (v b i) (tu i) hd (Nat.le_refl _)
  have bound (i : Nat) : P i<R := Nat.lt_of_lt_of_le (localData i).1 hr
  have const (t c : Nat) : pack R t (fun _ => c)=c*H11.Bloques.geometrica R t := by
    simpa [unidades] using packEscalar R t c (fun _ => 1)
  have obj : pack R (N+b) (fun i => if i<N then kt else 0)=kt*H11.Bloques.geometrica R N := by
    have h := empaquetaVentana R 0 N (N+b) (fun _ => kt) (by omega)
    have v0 : ventana 0 N (fun _ => kt)=(fun i => if i<N then kt else 0) := by funext i; simp [ventana]
    simpa [v0,const] using h
  rw [←empaquetaProducto D q R N b hb o e n s sel top,←const (N+b) ko,←obj]
  change pack R (N+b) P &&& _=_ ↔ _
  rw [andEmpaqueta _ _ _ _ _ (fun _ _ => hk) (fun i _ => by split <;> omega)
    (rangoPack _ _ _ (Nat.two_pow_pos r) (fun i _ => bound i))]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
  rw [cifraPack _ _ _ (Nat.two_pow_pos r) (fun i _ => bound i) i hi]
  have eq := localData i
  change P i < D^(6*q) ∧ _ at eq
  by_cases ini : i<N
  · simp only [ini,ite_true]
    rw [miraTres d q _ 1 M M hq h1 hM hM eq.1]
    exact and_congr (iff_of_eq (congrArg (·=1) eq.2.1)) (and_congr
        (iff_of_eq (congrArg (·=M) eq.2.2.1)) (iff_of_eq (congrArg (·=M) eq.2.2.2)))
  · simp only [ini,ite_false]
    rw [show (0 : Nat)=tres D q 0 0 0 by simp [tres],
        miraTres d q _ 0 0 0 hq (by omega) (by omega) (by omega) eq.1]
    simp only [tres,Nat.zero_mul,Nat.add_zero]
    exact and_congr (iff_of_eq (congrArg (·=0) eq.2.1)) (and_congr
        (iff_of_eq (congrArg (·=0) eq.2.2.1)) (iff_of_eq (congrArg (·=0) eq.2.2.2)))
end H21.Producto
