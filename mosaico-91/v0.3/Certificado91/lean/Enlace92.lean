import Vuelta92
import Contrato92

/-!
# Enlace entre el transporte de MOSAICO-92 y las ecuaciones positivas

El resto de X es el selector complementario de la primera fila.
En lectura, E11 se reduce a una igualdad entera usando C < t y d < R.
El cociente de E11 queda libre hasta efectuar esa reducción.
Adaptación de Enlace96 (A. Peña y colaboradores).
SPDX-License-Identifier: GPL-3.0-only
-/
namespace Mosaico96.Enlace92
open Mosaico96.Enlace
set_option maxHeartbeats 3000000

private theorem cota {R : Nat} (hR : 16 < R) {fs : List Int} (hb : binaria fs)
    (hn : fs ≠ []) : semillas R fs < 8*R^(fs.length-1) := by
  induction fs with
  | nil => exact False.elim (hn rfl)
  | cons f fs ih =>
    rw [binaria] at hb
    rw [semillas,List.length_cons,Nat.add_sub_cancel]
    by_cases e : fs = []
    · rw [e,semillas,Nat.mul_zero,List.length_nil,Nat.pow_zero]
      omega
    have hh := Nat.mul_le_mul_left R (ih hb.2.2 e)
    have len : fs.length ≠ 0 := by simpa using e
    rw [Nat.mul_succ,Nat.mul_left_comm R 8,←Nat.pow_succ',
      Nat.succ_eq_add_one,Nat.sub_one_add_one len] at hh
    omega

private theorem exacta {R W X t C Q d u : Nat}
    (hR : 16<R) (h3 : R*t=W) (hd : d<R) (ht : R≤t) (hC : C<t)
    (hs : u<8*t) (hx : X%W=u) (h11 : X+d = W*Q+(R-2)*C) :
    u+d = (R-2)*C := by
  have hm := Nat.mul_le_mul_right t (show 9≤R by omega)
  have hu : u+d < W := by omega
  have hc : (R-2)*C < W :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right C (Nat.sub_le R 2))
      (h3 ▸ Nat.mul_lt_mul_of_pos_left hC (by omega : 0<R))
  have e := congrArg (fun z => z%W) h11
  change (X+d)%W = (W*Q+(R-2)*C)%W at e
  rw [← Nat.mod_add_mod, hx, Nat.mod_eq_of_lt hu,
    Nat.add_comm (W*Q),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc] at e
  exact e

/-- La lectura admite cualquier r tal que R = 2^r > 16. -/
theorem necesario {R W X d r : Nat} {fs : List Int}
    (hR : 16 < R) (hr : R = 2^r) (hW : W = R^fs.length)
    (hd : 0 < d) (hn : fs ≠ []) (hb : binaria fs) (hx : X % W = semillas R fs)
    (h : cumple R W X d) : (d:Int) = 2*valorBits fs := by
  obtain ⟨t,G,C,Q,gd,gc,_,_,pc,_,pgd,pgc,h2,h3,h5,h8,h11,hm⟩ := h
  have hw : 0 < fs.length := by cases fs <;> simp_all
  obtain ⟨ht,hG⟩ := dimensiones (by omega) hw hW h3 h5
  have large : R ≤ t := by
    have ne : fs.length-1 ≠ 0 := by
      intro he
      rw [he,Nat.pow_zero] at ht
      omega
    rw [ht]
    simpa using Nat.pow_le_pow_right (by omega : 0 < R) (by omega : 1 ≤ fs.length-1)
  have hs : semillas R fs < 8*t := ht.symm ▸ cota hR hb hn
  have eq := exacta hR h3 (by omega : d<R) large (by omega : C<t) hs hx h11
  rw [hG] at hm
  obtain ⟨xs, hm', ha, hv⟩ := descomponer hr (by omega) hb (C:=C)
      (by omega : C < R^(fs.length-1)) hm
  have hres : (d:Int) + 2*resto R xs = 0 := by
    have h := congrArg (fun a : Nat => (a:Int)) eq
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega : 2≤R),
      show ((2:Nat):Int)=2 by decide] at h
    rw [identidadResto ha,hm',hv]
    omega
  have hval : ∀ ys : List (Int × Int), valor ys = valorBits (ys.map Prod.fst) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [valor,List.map_cons,valorBits,ih]
  have got := leeEntero (r:=r) (by omega) (by rw [hr]) (by omega) ha hres
  rwa [hval,hm'] at got

/-- En construcción se ensancha la fila y se escoge r = w+1. -/
theorem suficiente {R W X d : Nat} {fs : List Int}
    (hr : R = 2^(fs.length+1)) (hW : W = R^fs.length)
    (hw : 4 ≤ fs.length) (hb : binaria fs) (hx : X % W = semillas R fs)
    (hcola : W ≤ X) (hd : (d:Int) = 2*valorBits fs) : cumple R W X d := by
  have hR : 16<R := by
    rw [hr]
    exact Nat.lt_of_lt_of_le (show 16 < (2:Nat)^5 by decide)
      (Nat.pow_le_pow_right (n:=2) (i:=5) (j:=fs.length+1) (by decide) (by omega))
  let t := R^(fs.length-1)
  let G := unos R fs.length
  have h3 : R*t = W := by
    dsimp [t]
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega), hW]
  have h5 : (R-1)*G = W-1 := by
    dsimp [G]
    have h := geometrica (R:=R) (by omega) fs.length
    omega
  have hg : 0 < G := by
    dsimp [G]
    cases fs with
    | nil => simp at hw
    | cons f fs => rw [List.length_cons,unos]; omega
  have hwp : 0 < W := by rw [hW]; exact Nat.pow_pos (by omega)
  have hq : 0 < X / W := by
    by_cases hz : X/W = 0
    · have h := Nat.mod_add_div X W
      rw [hz,Nat.mul_zero,Nat.add_zero] at h
      have hmod := Nat.mod_lt X hwp
      omega
    exact Nat.pos_of_ne_zero hz
  cases fs with
  | nil => simp at hw
  | cons f fs =>
    have hn : fs ≠ [] := by intro he; simp [he] at hw
    obtain ⟨c,xs,hc,hfs,ha,hres,hsmall⟩ :=
      construyeEntero hb hn (R:=(R:Int)) (by rw [hr]) hd
    have he : ((f,c)::xs).length = (f::fs).length := by
      exact (List.length_map _).symm.trans (congrArg List.length hfs)
    obtain ⟨hbound,hmask⟩ := componer hr (by omega) ha
    rw [he] at hbound hmask
    let C := palabra R ((f,c)::xs)
    have hC : 0 < C := by unfold C; rw [palabra]; omega
    have hct : C < t := hbound
    refine ⟨t,G,C,X/W,R-d,t-C,by omega,hg,hC,hq,by omega,by omega,by omega,
         h3,h5,by omega,?_,hmask⟩
    rw [identidadResto ha,hfs,←hx] at hres
    have heq : X%W + d = (R-2) * C := by
      apply Int.ofNat_inj.mp
      rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega),
        show ((2:Nat):Int)=2 by decide]
      unfold C
      omega
    rw [← heq]
    have h := Nat.div_add_mod X W
    omega

#print axioms necesario
#print axioms suficiente
end Mosaico96.Enlace92
