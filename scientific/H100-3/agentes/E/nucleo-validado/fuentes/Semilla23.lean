import Celdas104
import Lean

namespace H23.Semilla
open Lean Elab Term H2.FichasE H22.Pistas.Campos H22.Pistas.Celdas
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def marca (n : Nat) := if n<2 then 460+n else n
def semilla (b : Nat) : Ficha := ⟨0,0,0,460+b⟩
def nuevaDe (t : Ficha) : Ficha := ⟨t.oeste,t.este,marca t.norte,t.sur⟩
def tablaNueva := semilla 0 :: semilla 1 :: tabla.map nuevaDe
def fichaNueva (j : Nat) := if j<2 then semilla j else nuevaDe (ficha (j-2))

elab "semillasJson%" : term => do
  let src ← IO.FS.readFile "H100-2.3/via-a/fichas-102.json"
  let arr ← IO.ofExcept ((←IO.ofExcept (Json.parse src)).getArr?)
  let ty := Lean.mkConst ``Ficha
  let mut xs := mkApp (Lean.mkConst ``List.nil [.zero]) ty
  for v in arr.reverse do
    let f ← IO.ofExcept v.getArr?
    unless f.size==4 do throwError "cuatro caras"
    let c ← IO.ofExcept (f.mapM (fun x => return mkNatLit (←x.getNat?)))
    let t := mkApp4 (Lean.mkConst ``Ficha.mk) c[0]! c[1]! c[2]! c[3]!
    xs := mkApp3 (Lean.mkConst ``List.cons [.zero]) ty t xs
  return xs

def literal : List Ficha := semillasJson%
theorem esLiteral : literal=tablaNueva := by rfl
theorem largo : tablaNueva.length=1289 := by rfl

theorem selLiteral {j : Nat} (hj : j<1289) :
    literal[j]?.getD ⟨0,0,0,0⟩ = fichaNueva j := by
  rw [esLiteral]
  cases j with
  | zero => rfl
  | succ j => cases j with
    | zero => rfl
    | succ i =>
      have hi : i<tabla.length := by rw [longitud]; change i<1287; omega
      have xx : i<(tabla.map nuevaDe).length := by simpa
      simp [tablaNueva,fichaNueva,ficha,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem xx,
        show ¬i+1+1<2 by omega]

structure Raster0 (w N : Nat) (j : Nat → Nat) : Prop where
  ancho : 0<w
  alto : w≤N
  indice : ∀ i<N,j i<1289
  horizontal : ∀ i<N,(fichaNueva (j i)).oeste=if i=0 then 0 else (fichaNueva (j (i-1))).este
  vertical : ∀ i<N,(fichaNueva (j i)).norte=if i<w then 0 else (fichaNueva (j (i-w))).sur
  finH : (fichaNueva (j (N-1))).este=0
  finV : (fichaNueva (j (N-w))).sur=0

theorem inicial {w N j} (r : Raster0 w N j) {i} (hi : i<w) : j i<2 := by
  have v := r.vertical i (Nat.lt_of_lt_of_le hi r.alto)
  rw [if_pos hi] at v
  by_cases h : j i<2
  · exact h
  · simp only [fichaNueva,if_neg h,nuevaDe,marca] at v
    split at v <;> omega

private theorem limvieja {j : Nat} (h : j<1287) : ficha j∈tabla := by
  have hi : j<tabla.length := by rw [longitud]; exact h
  simp [ficha,List.getElem?_eq_getElem hi,List.getElem_mem]

theorem perfil {j : Nat} (h : j<1287) :
    (ficha j).sur≤458 ∧ (ficha j).norte≤458 ∧ (ficha j).sur≠1 ∧
    ((ficha j).norte<2 → (ficha j).oeste=0 ∨ 125≤(ficha j).oeste) ∧
    (2≤(ficha j).norte → (ficha j).este≤124) ∧
    ((ficha j).norte<2 → 2≤(ficha j).sur) := by
  let b (t : Ficha) := decide (t.sur≤458 ∧ t.norte≤458 ∧ t.sur≠1 ∧
    (t.norte<2 → t.oeste=0 ∨ 125≤t.oeste) ∧ (2≤t.norte → t.este≤124) ∧
    (t.norte<2 → 2≤t.sur))
  have hh : tabla.all b=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hh _ (limvieja h))

private theorem distingue {a b : Nat} (ha : a≤458) (hb : b<2) :
    marca a=460+b → a=b := by unfold marca; split <;> omega

private theorem sinMarca {a b : Nat} (hb : b≤458) :
    marca a=b → a=b := by unfold marca; split <;> omega

theorem primerCorte (P : Nat → Prop) (N : Nat) :
    ∃ K, K≤N ∧ (∀ i<K, ¬P i) ∧ (K=N ∨ P K) := by
  classical
  induction N with
  | zero => exact ⟨0, by omega, by omega, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,kn,ant,eq|c⟩ := ih
    · subst k
      by_cases h : P n
      · exact ⟨n,by omega,ant,Or.inr h⟩
      · exact ⟨n+1,by omega,fun i hi => by
          by_cases e : i=n
          · simpa [e] using h
          · exact ant i (by omega),Or.inl rfl⟩
    · exact ⟨k,by omega,ant,Or.inr c⟩

theorem quitaFila {w N j} (r : Raster0 w N j) :
    ∃ K, ∃ f k : Nat → Nat, (∀ i<w, f i=j i ∧ f i≤1) ∧
      (∀ i<K, k i<1287) ∧ Raster w K f (fun i=>ficha (k i)) := by
  classical
  have hw := r.ancho
  have hn := r.alto
  let k (i : Nat) := j (w+i)-2
  obtain ⟨K,cap,antes,fin⟩ := primerCorte (fun i=>j (w+i)<2) (N-w)
  have previo (i : Nat) (hi : i<K) : 2≤j (w+i) := by have := antes i hi; omega
  have ix (i : Nat) (hi : i<K) : k i<1287 := by
    have i1 := r.indice (w+i) (by omega)
    dsimp [k]; omega
  have ord (i : Nat) (hi : i<K) : fichaNueva (j (w+i))=nuevaDe (ficha (k i)) := by
    simp [fichaNueva,k,show ¬j (w+i)<2 by have := previo i hi; omega]
  have prim (i : Nat) (hi : i<w) : fichaNueva (j i)=semilla (j i) := by
    simp [fichaNueva,inicial r hi]
  have cierreV : (fichaNueva (j K)).sur=0 := by
    rcases fin with eq|ff
    · simpa [eq] using r.finV
    · by_cases eq : K=N-w
      · simpa [eq] using r.finV
      · have v := r.vertical (w+K) (by omega)
        simpa [fichaNueva,ff,semilla] using v.symm
  have wk : w≤K := by
    by_cases h : K<w
    · rw [prim K h] at cierreV
      simp [semilla] at cierreV
    · omega
  have bordH : (fichaNueva (j (w+K-1))).este=0 := by
    rcases fin with eq|ff
    · simpa [show w+K=N by omega] using r.finH
    · by_cases eq : K=N-w
      · simpa [show w+K=N by omega] using r.finH
      · have h := r.horizontal (w+K) (by omega)
        rw [if_neg (show w+K≠0 by omega)] at h
        simpa only [fichaNueva,if_pos ff,semilla] using h.symm
  refine ⟨K,j,k,fun i hi=>⟨rfl,by have := inicial r hi; omega⟩,ix,hw,wk,
    fun i hi=>limvieja (ix i hi),?_,?_,?_,?_⟩
  · intro i hi
    have h := r.horizontal (w+i) (by omega)
    rw [ord i hi,if_neg (show w+i≠0 by omega)] at h
    by_cases iz : i=0
    · subst i
      simpa [prim (w-1) (by omega),nuevaDe,semilla] using h
    · rw [show w+i-1=w+(i-1) by omega,ord (i-1) (by omega)] at h
      simpa [iz,nuevaDe] using h
  · intro i hi
    have v := r.vertical (w+i) (by omega)
    rw [ord i hi,if_neg (show ¬w+i<w by omega),Nat.add_sub_cancel_left] at v
    by_cases iw : i<w
    · rw [prim i iw] at v
      exact (if_pos iw).symm ▸ distingue (perfil (ix i hi)).2.1 (inicial r iw) v
    · rw [show i=w+(i-w) by omega,ord (i-w) (by omega)] at v
      change marca (ficha (k (w+(i-w)))).norte=(ficha (k (i-w))).sur at v
      rw [show w+(i-w)=i by omega] at v
      rw [if_neg iw]
      exact sinMarca (perfil (ix (i-w) (by omega))).1 v
  · rw [show w+K-1=w+(K-1) by omega,ord (K-1) (by omega)] at bordH
    exact bordH
  · rw [show K=w+(K-w) by omega,ord (K-w) (by omega)] at cierreV
    exact cierreV

#print axioms esLiteral
#print axioms quitaFila
end H23.Semilla
