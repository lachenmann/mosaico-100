import Resultado27

/- Unicidad aritmética y restricción de los índices de sección.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace E28.Unicidad
open Etapa15 H11.Fuente
set_option maxHeartbeats 1500000
variable {e p s i j r t : Nat}

/-- Predicado numérico. No se usa aquí la equivalencia con la admisión. -/
def Imagen (e p : Nat) : Prop :=
  ∃ i r : Nat, 0<i ∧ 0<r ∧ Emite i r ∧ e*(p*p)=2*q i*(r*r)

theorem qImpar (hi : 0<i) : q i % 2 = 1 := by
  have h : 2 ∣ B i := qdvd hi
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [q, Nat.pow_two, Nat.add_mod, Nat.mul_mod, h0]

/-- Un par fijo determina a lo sumo un código y un valor emitido. -/
theorem unico (hr : 0<r) (ht : 0<t)
    (h : e*(p*p)=2*q i*(r*r)) (k : e*(p*p)=2*q j*(t*t)) :
    i=j ∧ r=t := by
  apply Etapa15.unico hr ht
  rw [Nat.pow_two, Nat.pow_two]
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
  rw [← Nat.mul_assoc, ← Nat.mul_assoc 2 (q j), ← h, ← k]

/-- Dos puntos de una sección corresponden al mismo código.
    La razón entre salida y entrada es constante en esa sección. -/
theorem proporcion (hr : 0<r) (ht : 0<t)
    (h : e*(p*p)=2*q i*(r*r)) (k : e*(s*s)=2*q j*(t*t)) :
    i=j ∧ r*s=t*p := by
  have hp : 0<p := by
    have : 0<e*(p*p) := h.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) (qpos i)) (Nat.mul_pos hr hr)
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left this)
  have hs : 0<s := by
    have : 0<e*(s*s) := k.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) (qpos j)) (Nat.mul_pos ht ht)
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left this)
  apply Etapa15.unico (Nat.mul_pos hr hs) (Nat.mul_pos ht hp)
  apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
  rw [Nat.pow_two, Nat.pow_two]
  calc
    _ = 2*q i*(r*r)*(s*s) := by ac_rfl
    _ = 2*q j*(t*t)*(p*p) := by rw [← h, ← k]; ac_rfl
    _ = _ := by ac_rfl

/-- Una representación numérica fija describe la sección completa, incluso
    cuando la sección está vacía. La condición sobre la salida se conserva. -/
theorem seccion (hi : 0<i) (hr : 0<r) (h : e*(p*p)=2*q i*(r*r)) :
    Imagen e s ↔ ∃ t : Nat, 0<t ∧ Emite i t ∧ r*s=t*p := by
  constructor
  · rintro ⟨j,t,_,ht,hem,k⟩
    obtain ⟨rfl,heq⟩ := proporcion hr ht h k
    exact ⟨t,ht,hem,heq⟩
  · rintro ⟨t,ht,hem,heq⟩
    have he : 0<e*(p*p) := h.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) (qpos i)) (Nat.mul_pos hr hr)
    have hp : 0<p*p := Nat.pos_of_mul_pos_left he
    refine ⟨i,t,hi,ht,hem,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      _ = e*(p*p)*(s*s) := by ac_rfl
      _ = 2*q i*(r*s)*(r*s) := by rw [h]; ac_rfl
      _ = 2*q i*(t*p)*(t*p) := by rw [heq]
      _ = _ := by ac_rfl

/-- Si r/p = u/v en términos coprimos, se tiene e v² = 2 q(i) u².
    El denominador es impar porque su cuadrado divide a 2 q(i). -/
theorem reduce (hi : 0<i) (hr : 0<r) (h : e*(p*p)=2*q i*(r*r)) :
    ∃ u v g : Nat, Nat.Coprime v u ∧ 0<g ∧ p=g*v ∧ r=g*u ∧
    e*v^2=2*q i*u^2 ∧ v^2 ∣ 2*q i ∧ v%2=1 := by
  let g := Nat.gcd p r
  let v := p/g
  let u := r/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right p hr
  have hcop : Nat.Coprime v u := Nat.coprime_div_gcd_div_gcd hg
  have ep : g*v=p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p r)
  have er : g*u=r := Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
  have eq : e*v^2=2*q i*u^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg (n:=2))
    rw [Nat.pow_two, Nat.pow_two, Nat.pow_two]
    calc
      _ = e*((g*v)*(g*v)) := by ac_rfl
      _ = 2*q i*((g*u)*(g*u)) := by rw [ep,er,h]
      _ = _ := by ac_rfl
  have hd : v^2 ∣ 2*q i := (hcop.pow 2 2).dvd_of_dvd_mul_right
    (show v^2 ∣ 2*q i*u^2 by rw [←eq]; exact Nat.dvd_mul_left _ _)
  refine ⟨u,v,g,hcop,hg,ep.symm,er.symm,eq,hd,?_⟩
  by_cases hv : v%2=0
  · have h4 : 4 ∣ 2*q i := Nat.dvd_trans
      (show 2^2 ∣ v^2 by
        rw [Nat.pow_two,Nat.pow_two]
        exact Nat.mul_dvd_mul (Nat.dvd_of_mod_eq_zero hv) (Nat.dvd_of_mod_eq_zero hv)) hd
    have := qImpar hi
    omega
  · omega

theorem par (h : Imagen e p) : e%2=0 := by
  obtain ⟨i,r,hi,hr,_,eq⟩ := h
  obtain ⟨u,v,g,_,_,_,_,eq',_,hv⟩ := reduce hi hr eq
  have a := congrArg (fun t : Nat => t%2) eq'
  change e*v^2%2=2*q i*u^2%2 at a
  rw [Nat.mul_assoc 2, Nat.mul_mod_right, Nat.mul_mod, Nat.pow_two, Nat.mul_mod v, hv] at a
  simpa using a

theorem impar (he : e%2=1) : ¬ Imagen e p := by
  intro h
  have := par h
  omega

#print axioms qImpar
#print axioms unico
#print axioms proporcion
#print axioms seccion
#print axioms reduce
#print axioms par
#print axioms impar
end E28.Unicidad

