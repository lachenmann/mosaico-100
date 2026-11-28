import Hileras104
namespace H22.Pistas.Hileras
open H2.FichasE H22.Pistas.Filas H22.Pistas.Campos H22.Pistas.Celdas

private theorem pega {a b c xs ys ns ss} (h : Barrido a xs ys b) (g : Barrido b ns ss c) :
    Barrido a (xs++ns) (ys++ss) c := by
  induction h with
  | borde => simpa using g
  | paso p _ ih => exact .paso p (ih g)

private theorem segmento (n : Nat) (f : Nat → Ficha) (bord : Nat → Nat)
    (leg : ∀ i<n, f i∈tabla) (o : ∀ i<n, (f i).oeste=bord i)
    (e : ∀ i<n, (f i).este=bord (i+1)) :
    Barrido (bord 0) ((List.range n).map (fun i => (f i).norte))
      ((List.range n).map (fun i => (f i).sur)) (bord n) := by
  induction n with
  | zero => exact .borde _
  | succ n ih =>
    have prev := ih (fun i h => leg i (by omega)) (fun i h => o i (by omega)) (fun i h => e i (by omega))
    have step : Barrido (bord n) [(f n).norte] [(f n).sur] (bord (n+1)) := by
      rw [←o n (by omega),←e n (by omega)]
      exact .paso (leg n (by omega)) (.borde _)
    simpa [List.range_succ] using pega prev step

structure Recorrido (w : Nat) (raw : Nat → Nat) where
  h : Nat
  positivo : 0<h
  filas : Nat → List Nat
  primera : filas 0=(List.range w).map raw
  paso : ∀ u<h, Barrido (if u=0 then 0 else 124) (filas u) (filas (u+1)) 124
  acepta : (filas h).head?=some 429 ∨ (filas h).head?=some 430

theorem extrae {w N raw t} (r : Raster w N raw t) (bits : ∀ i<w,raw i≤1) :
    Nonempty (Recorrido w raw) := by
  obtain ⟨j,jn,js,wj,jm,marca⟩ := primeraMarca r bits
  have hw := r.ancho
  let h := j/w
  have eqj : j=h*w := by
    have dv := Nat.mod_add_div j w
    simpa [jm,h,Nat.mul_comm] using dv.symm
  have hh : 0<h := by
    by_cases z : h=0
    · rw [z,Nat.zero_mul] at eqj
      omega
    · exact Nat.pos_of_ne_zero z
  let color (u i : Nat) := if u=0 then raw i else (t ((u-1)*w+i)).sur
  let filas (u : Nat) := (List.range w).map (color u)
  let bord (i : Nat) := if i=0 then 0 else (t (i-1)).este
  have inicio (u : Nat) (uh : u≤h) : bord (u*w)=(if u=0 then 0 else 124) := by
    by_cases z : u=0
    · simp [bord,z]
    · have ul : u*w≤j := eqj ▸ Nat.mul_le_mul_right w uh
      have west := r.horizontal (u*w) (by omega)
      have m := marca (u*w) (Nat.mul_pos (by omega) hw) ul (Nat.mul_mod_left u w)
      simpa [bord,z] using (west.symm.trans m)
  have head : color h 0=(t j).norte := by
    have ev := r.vertical j jn
    have es : j-w=(h-1)*w := by
      rw [Nat.sub_mul, Nat.one_mul, ←eqj]
    simpa [color,show h≠0 by omega,show ¬j<w by omega,es] using ev.symm
  have firstOf (u : Nat) : (filas u).head?=some (color u 0) := by
    obtain ⟨a,wa⟩ := Nat.exists_eq_succ_of_ne_zero (show w≠0 by omega)
    simp [filas,wa,List.range_succ_eq_map]
  refine ⟨⟨h,hh,filas,by simp [filas,color],?_,?_⟩⟩
  · intro u uh
    have bound : (u+1)*w≤j := eqj ▸ Nat.mul_le_mul_right w uh
    have full : u*w+w≤j := by simpa [Nat.succ_mul] using bound
    let f (i : Nat) := t (u*w+i)
    have row := segmento w f (fun i => bord (u*w+i))
      (fun i hi => r.legal _ (by omega))
      (fun i hi => r.horizontal _ (by omega))
      (fun i hi => by simp [bord,f,Nat.add_assoc])
    have before : ((List.range w).map fun i => (f i).norte)=filas u := by
      apply List.map_congr_left
      intro i hi
      have ii := List.mem_range.mp hi
      rw [show (f i).norte=(t (u*w+i)).norte by rfl,r.vertical _ (by omega)]
      by_cases z : u=0
      · simp [color,z,ii]
      · obtain ⟨v,uv⟩ := Nat.exists_eq_succ_of_ne_zero z
        simp [color,uv,Nat.succ_mul,show ¬v*w+w+i<w by omega,show v*w+w+i-w=v*w+i by omega]
    have after : ((List.range w).map fun i => (f i).sur)=filas (u+1) := by simp [filas,color,f]
    rw [before,after,Nat.add_zero,←Nat.succ_mul,inicio u (by omega),inicio (u+1) uh] at row
    simpa using row
  · rw [firstOf,head]
    simpa [senal] using js

#print axioms extrae
end H22.Pistas.Hileras
