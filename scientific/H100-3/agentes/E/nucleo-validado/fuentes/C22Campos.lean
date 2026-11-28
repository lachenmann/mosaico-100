import C21Bordes
import C22Prefijo
namespace H22.Campos
open H21.Producto H11.Balance H11.REGDigitos H2.Campos H2.FichasE
set_option maxHeartbeats 3000000
/-- Variante de la observación histórica C21Observacion: el operador de bits
observa los N sitios y una única celda de salida vertical. -/
def ObservacionesCortas (N b M : Nat) (o e n s : Nat → Nat) (sel : Nat → List Nat) (top : Nat → Nat) :=
  ∀ i, i≤N →
    let x := ventana 0 N sel i
    let y := ventana 1 N sel i
    let z := ventana b N sel i
    x.length=(if i<N then 1 else 0) ∧
    (x.map o).sum+(y.map e).sum=(if i<N then M else 0) ∧
    (x.map n).sum+(z.map s).sum+ventana 0 b top i=(if i<N then M else 0)

theorem observaPrefijo (d r q M N b : Nat) (hb : 0<b)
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
    Y &&& (Ko*H11.Bloques.geometrica R (N+1))=Kt*H11.Bloques.geometrica R N ↔
      ObservacionesCortas N b M o e n s sel top := by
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
  have obs : pack R (N+b) (fun i => if i≤N then ko else 0)=ko*H11.Bloques.geometrica R (N+1) := by
    have h := empaquetaVentana R 0 (N+1) (N+b) (fun _ => ko) (by omega)
    have v0 : ventana 0 (N+1) (fun _ => ko)=(fun i => if i≤N then ko else 0) := by
      funext i; simp [ventana,Nat.lt_succ_iff]
    simpa [v0,const] using h
  rw [←empaquetaProducto D q R N b hb o e n s sel top,←obs,←obj]
  change pack R (N+b) P &&& _=_ ↔ _
  rw [andEmpaqueta _ _ _ _ _ (fun i _ => by split <;> omega) (fun i _ => by split <;> omega)
    (rangoPack _ _ _ (Nat.two_pow_pos r) (fun i _ => bound i))]
  have restr : (∀ i<N+b, digito R (pack R (N+b) P) i &&& (if i≤N then ko else 0) =
      if i<N then kt else 0) ↔ ∀ i≤N, P i &&& ko = if i<N then kt else 0 := by
    constructor
    · intro eq i hi
      have lt : i<N+b := by omega
      have cifra : digito R (pack R (N+b) P) i=P i :=
        cifraPack R (N+b) P (Nat.two_pow_pos r) (fun i _ => bound i) i lt
      simpa [hi,cifra] using eq i lt
    · intro eq i lt
      by_cases hi : i≤N
      · have cifra : digito R (pack R (N+b) P) i=P i :=
          cifraPack R (N+b) P (Nat.two_pow_pos r) (fun i _ => bound i) i lt
        simpa [hi,cifra] using eq i hi
      · simp [hi,show ¬i<N by omega]
  rw [restr]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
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
#print axioms observaPrefijo
end H22.Campos
