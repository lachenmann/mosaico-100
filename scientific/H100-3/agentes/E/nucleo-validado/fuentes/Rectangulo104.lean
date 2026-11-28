import Filas104
import Celdas104

namespace H22.Pistas.Rectangulo
open H2.FichasE H22.Pistas.Campos H22.Pistas.Filas H22.Pistas.Celdas
set_option maxHeartbeats 2000000

inductive Filas (w : Nat) : Nat → List Nat → Nat → Prop where
  | ultima {ini ns} (hn : ns.length=w) (fila : Barrido ini ns (List.replicate w 0) 0) :
      Filas w ini ns 1
  | paso {ini ns ss h} (hn : ns.length=w) (fila : Barrido ini ns ss 124)
      (resto : Filas w 124 ss h) : Filas w ini ns (h+1)

private structure Linea (ini fin : Nat) (ns ss : List Nat) (t : Nat → Ficha) : Prop where
  tam : ns.length=ss.length
  legal : ∀ i<ns.length,t i∈tabla
  hor : ∀ i<ns.length,(t i).oeste=if i=0 then ini else (t (i-1)).este
  norte : ∀ i<ns.length,(t i).norte=ns[i]?.getD 0
  sur : ∀ i<ns.length,(t i).sur=ss[i]?.getD 0
  finH : (if ns.length=0 then ini else (t (ns.length-1)).este)=fin

private theorem linea {ini fin : Nat} {ns ss : List Nat} (b : Barrido ini ns ss fin) :
    ∃ t, Linea ini fin ns ss t := by
  induction b with
  | borde w => exact ⟨fun _ => ⟨0,0,0,0⟩,rfl,by simp,by simp,by simp,by simp,rfl⟩
  | @paso w e n s ns ss fin hf _ ih =>
    obtain ⟨u,p⟩ := ih
    let f : Nat → Ficha := fun i => match i with | 0 => ⟨w,e,n,s⟩ | j+1 => u j
    refine ⟨f,by simp [p.tam],?_,?_,?_,?_,?_⟩
    · intro i hi; cases i with
      | zero => exact hf
      | succ i => exact p.legal i (by simpa using hi)
    · intro i hi; cases i with
      | zero => rfl
      | succ i =>
        have h := p.hor i (by simpa using hi)
        cases i <;> simpa [f] using h
    · intro i hi; cases i with
      | zero => rfl
      | succ i => exact p.norte i (by simpa using hi)
    · intro i hi; cases i with
      | zero => rfl
      | succ i => exact p.sur i (by simpa using hi)
    · have h := p.finH
      cases hh : ns.length with
      | zero => simpa [hh,f] using h
      | succ k => simpa [hh,f] using h

private structure Plano (w N ini : Nat) (ns : List Nat) (t : Nat → Ficha) : Prop where
  alto : w≤N
  legal : ∀ i<N,t i∈tabla
  hor : ∀ i<N,(t i).oeste=if i=0 then ini else (t (i-1)).este
  vert : ∀ i<N,(t i).norte=if i<w then ns[i]?.getD 0 else (t (i-w)).sur
  finH : (t (N-1)).este=0
  finV : (t (N-w)).sur=0

private theorem arma {w ini h : Nat} {ns : List Nat} (hw : 0<w) (f : Filas w ini ns h) :
    ∃ t, Plano w (h*w) ini ns t := by
  induction f with
  | @ultima ini ns hn b =>
    obtain ⟨t,l⟩ := linea b
    rw [Nat.one_mul]
    refine ⟨t,Nat.le_refl _,fun i hi => l.legal i (by omega),fun i hi => l.hor i (by omega),
      fun i hi => by simpa [hi] using l.norte i (by omega),?_,?_⟩
    · simpa [hn,Nat.ne_of_gt hw] using l.finH
    · have e := l.sur 0 (by omega)
      simpa [Nat.sub_self,hw,List.getElem?_replicate] using e
  | @paso ini ns ss h hn b _ ih =>
    obtain ⟨a,l⟩ := linea b
    obtain ⟨u,p⟩ := ih
    let t := fun i => if i<w then a i else u (i-w)
    rw [Nat.succ_mul]
    have alto := p.alto
    refine ⟨t,by omega,?_,?_,?_,?_,?_⟩
    · intro i hi; by_cases lo : i<w
      · simpa [t,lo] using l.legal i (by omega)
      · simpa [t,lo] using p.legal (i-w) (by omega)
    · intro i hi; by_cases lo : i<w
      · simpa [t,lo,show i-1<w by omega] using l.hor i (by omega)
      · have rest := p.hor (i-w) (by omega)
        by_cases eq : i=w
        · subst i
          have borde : (a (w-1)).este=124 := by simpa [hn,Nat.ne_of_gt hw] using l.finH
          simpa [t,Nat.ne_of_gt hw,show w-1<w by omega,borde] using rest
        · have ii : i≠0 := by omega
          have hh : i-w≠0 := by omega
          have nm : ¬i-1<w := by omega
          have off : i-1-w=i-w-1 := by omega
          simpa [t,lo,ii,hh,nm,off] using rest
    · intro i hi; by_cases lo : i<w
      · simpa [t,lo] using l.norte i (by omega)
      · have rest := p.vert (i-w) (by omega)
        by_cases row : i-w<w
        · have sur := l.sur (i-w) (by omega)
          simpa [t,lo,row,sur] using rest
        · simpa [t,lo,row] using rest
    · have out : ¬h*w+w-1<w := by omega
      simpa [t,out,show h*w+w-1-w=h*w-1 by omega] using p.finH
    · have out : ¬h*w<w := by omega
      simpa [t,out] using p.finV

theorem deFilas {w h : Nat} {ns : List Nat} (hw : 0<w) (f : Filas w 0 ns h) :
    ∃ t, Raster w (h*w) (fun i => ns[i]?.getD 0) t := by
  obtain ⟨t,p⟩ := arma hw f
  exact ⟨t,hw,p.alto,p.legal,p.hor,p.vert,p.finH,p.finV⟩

theorem indices {w h : Nat} {ns : List Nat} (hw : 0<w) (f : Filas w 0 ns h) :
    ∃ j : Nat → Nat, (∀ i<h*w,j i<q) ∧
      Raster w (h*w) (fun i => ns[i]?.getD 0) (fun i => ficha (j i)) := by
  obtain ⟨t,r⟩ := deFilas hw f
  have ix (i : Nat) (hi : i<h*w) : ∃ j, j<q ∧ ficha j=t i := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (r.legal i hi)
    exact ⟨j,by simpa [longitud] using hj,by simpa [ficha,List.getElem?_eq_getElem hj] using eq⟩
  classical
  let j := fun i => if p : i<h*w then (ix i p).choose else 0
  have ec (i : Nat) (hi : i<h*w) : j i<q ∧ ficha (j i)=t i := by simpa [j,hi] using (ix i hi).choose_spec
  have npos := r.alto
  refine ⟨j,fun i hi => (ec i hi).1,r.ancho,r.alto,?_,?_,?_,?_,?_⟩
  · intro i hi; rw [(ec i hi).2]; exact r.legal i hi
  · intro i hi; rw [(ec i hi).2,(ec (i-1) (by omega)).2]; exact r.horizontal i hi
  · intro i hi; rw [(ec i hi).2,(ec (i-w) (by omega)).2]; exact r.vertical i hi
  · rw [(ec _ (by omega)).2]; exact r.finH
  · rw [(ec _ (by omega)).2]; exact r.finV

#print axioms indices
end H22.Pistas.Rectangulo
