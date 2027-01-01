import Especificacion28
import Unicidad28
/- SPDX-License-Identifier: GPL-3.0-only -/
namespace E28
open E27.Resultado H11.Fuente Etapa15
variable {e p r i k : Nat}

theorem soloPares (h : mosaico.admite e p) : e%2=0 :=
  Unicidad.par ((imagenTotal e p).mp h)

theorem vaciaImpar (he : e%2=1) (p : Nat) : ¬ mosaico.admite e p :=
  fun h => Unicidad.impar he ((imagenTotal e p).mp h)

theorem escala (hi : 0<i) (hr : 0<r) (h : e*(p*p)=2*q i*(r*r)) (s : Nat) :
    mosaico.admite e s ↔ ∃ t : Nat, 0<t ∧ Emite i t ∧ r*s=t*p :=
  (imagenTotal e s).trans (Unicidad.seccion hi hr h)

theorem clasifica (h : mosaico.admite e p) :
    ∃ i r : Nat, 0<i ∧ 0<r ∧ Emite i r ∧ e*(p*p)=2*q i*(r*r) ∧
      ∀ s : Nat, mosaico.admite e s ↔ ∃ t : Nat, 0<t ∧ Emite i t ∧ r*s=t*p := by
  obtain ⟨i,r,hi,hr,hem,he⟩ := (imagenTotal e p).mp h
  exact ⟨i,r,hi,hr,hem,he,escala hi hr he⟩

theorem dilata (hi : 0<i) (hk : 0<k) (hp : 0<p) :
    mosaico.admite (2*q i*(k*k)) p ↔ Emite i (k*p) := by
  have h := escala (e:=2*q i*(k*k)) (p:=1) hi hk (by simp) p
  rw [h]
  constructor
  · rintro ⟨t,_,hem,eq⟩
    rw [Nat.mul_one] at eq
    rwa [eq]
  · intro hem
    exact ⟨k*p,Nat.mul_pos hk hp,hem,by simp⟩

#print axioms soloPares
#print axioms vaciaImpar
#print axioms escala
#print axioms clasifica
#print axioms dilata
end E28
