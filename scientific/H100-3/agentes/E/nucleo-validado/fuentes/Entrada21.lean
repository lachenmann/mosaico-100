import A21Techo
import A21Marcas
import Transporte21
import Lineas21

namespace H21.Entrada
open H21.Fichas H21.Lineas H11.Balance H11.Bloques H11.REGDigitos

def superior (w e p i : Nat) := (tope w e p)[i]?.getD 0

theorem longitud (w e p : Nat) (hw : 0<w) : (tope w e p).length=40*w := by
  cases w with
  | zero => omega
  | succ k => exact largoFila k _

theorem lista (w e p : Nat) (hw : 0<w) : toma (40*w) (superior w e p)=tope w e p := by
  change toma (40*w) (fun i => (tope w e p)[i]?.getD 0)=_
  rw [←longitud w e p hw]
  exact deLista _ _

private theorem enCola (xs : List Nat) (i : Nat) (hi : i+1<xs.length) :
    xs[i+1]?.getD 0 ∈ xs.tail := by
  cases xs with
  | nil => simp at hi
  | cons x xs =>
    have h : i<xs.length := by simpa using hi
    simp only [List.getElem?_cons_succ,List.tail_cons,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.getElem_mem ..

theorem pequeno (w e p i : Nat) (hw : 0<w) (hi : i<40*w) : superior w e p i≤6 := by
  have lim : i<(tope w e p).length := by rwa [longitud _ _ _ hw]
  cases w with
  | zero => omega
  | succ k =>
    cases i with
    | zero =>
      change 5+(decide (e%2=1)).toNat≤6
      cases decide (e%2=1) <;> decide
    | succ i =>
      let st : H100.Interprete.Estado := ⟨0,H12.Aristas.inicial e p⟩
      have le := interioresEstado k st
      let xs := tope (k+1) e p
      have z := le _ (enCola xs i lim)
      change xs[i+1]?.getD 0≤6
      omega

theorem separa {d k e p I c : Nat} (hd : 0<d) (he : e<2^(d+1)) (hp : p<2^(d+1)) :
    let R := 2^(d+1)
    let w := k+1
    let W := R^w
    let G₂ := (1+W)*geometrica R w
    I &&& G₂=I → I=e+W*p+(R-2)*c → c &&& (2^d*G₂+(2^d-1)*R^k)=0 →
    e<2^w ∧ p<2^w ∧
    pack R (40*w) (superior w e p)=geometrica R (40*w)+2*geometrica W 40+I+2 := by
  intro R w W G₂ incl eq gu
  obtain ⟨f,g,hf,hg,hI,ef,pg⟩ := (H21.Transporte.conjunta d k e p I hd he hp).mp
    ⟨incl,c,eq,gu⟩
  refine ⟨ef ▸ rangoPack 2 w f (by decide) (fun i hi => Nat.lt_succ_of_le (hf i hi)),
    pg ▸ rangoPack 2 w g (by decide) (fun i hi => Nat.lt_succ_of_le (hg i hi)),?_⟩
  have hw : 0<w := Nat.zero_lt_succ _
  have t := techoPack R w e p hw f g hf hg ef pg
  rw [packListaInd,longitud w e p hw] at t
  rw [hI]
  exact t

theorem fabrica {d k e p : Nat} (hd : 0<d) (he : e<2^(d+1)) (hp : p<2^(d+1))
    (pe : 0<e) (we : e<2^(k+1)) (wp : p<2^(k+1)) :
    let R := 2^(d+1)
    let w := k+1
    let W := R^w
    let G₂ := (1+W)*geometrica R w
    ∃ I c, 0<I ∧ I &&& G₂=I ∧ I=e+W*p+(R-2)*c ∧ c &&& (2^d*G₂+(2^d-1)*R^k)=0 ∧
      pack R (40*w) (superior w e p)=geometrica R (40*w)+2*geometrica W 40+I+2 := by
  intro R w W G₂
  let f := H11.REGDigitos.digito 2 e
  let g := H11.REGDigitos.digito 2 p
  have bit (v j : Nat) : digito 2 v j≤1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<2))
  let I := pack R w f+W*pack R w g
  have ef := (reconstruye 2 w e (by decide) we).symm
  have pg := (reconstruye 2 w p (by decide) wp).symm
  obtain ⟨inc,c,ec,gua⟩ := (H21.Transporte.conjunta d k e p I hd he hp).mpr
    ⟨f,g,fun i _ => bit e i,fun i _ => bit p i,rfl,ef,pg⟩
  exact ⟨I,c,by omega,inc,ec,gua,(separa hd he hp inc ec gua).2.2⟩

#print axioms separa
#print axioms fabrica
end H21.Entrada
