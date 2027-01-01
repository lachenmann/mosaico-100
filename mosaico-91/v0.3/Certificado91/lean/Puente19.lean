import Carga19
namespace E19.Puente
open E19.Barrido E19.Contadores E19.Carga E18.Puente E18.Cinta
open E16.Transporte H11.Fuente Etapa15
open Mosaico96 Mosaico96.Enlace Mosaico96.Enlace92

variable {S R : Type} [DecidableEq R] (P : Programa S (Reg R))

theorem sonido (ida : Ida) {i p B r X : Nat} {bs : List Bool}
    (_hi : 0<i) (hp : 0<p) (hB : 16<B) (hr : B=2^r)
    (h : CierrePlano (motor P) (2*q i*(p*p)) B X bs) :
    num P (q i * p^2) := by
  obtain ⟨ht,hx,ha⟩ := h
  obtain ⟨ps,k,rfl,hc⟩ := techo_iff.mp ht
  have hm := (lector P ps).mp ⟨k,hc⟩
  have hd := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) (qpos i)) (Nat.mul_pos hp hp)
  obtain ⟨hb,hv⟩ := cifras ps k
  have eq := ida (fs:=(E18.Cinta.palabra ps k).map entero) hB hr
    (show B^(E18.Cinta.palabra ps k).length=B^((E18.Cinta.palabra ps k).map entero).length
       by simp) hd (by simp [E18.Cinta.palabra]) hb hx ha
  rw [hv] at eq
  have : q i * p^2=numero ps := by
    rw [Nat.pow_two]
    rw [Nat.mul_assoc] at eq
    omega
  rwa [this]

theorem grande (vuelta : Vuelta) {i p : Nat} (_hi : 0<i) (hp : 0<p)
    (h : num P (q i*p^2)) (umbral : Nat) :
    ∃ w₀ : Nat, ∀ w ≥ w₀, ∃ bs : List Bool, bs.length=w ∧
      let B := 2^(w+1)
      umbral < B ∧ 16<B ∧ ∀ t : Nat, 0<t →
        CierrePlano (motor P) (2*q i*(p*p)) B (semillas B (bs.map entero) + B^w*t) bs := by
  have hd := Nat.mul_pos (qpos i) (Nat.pow_pos hp (n:=2))
  obtain ⟨ps,e⟩ := representa hd
  have hh := (lector P ps).mpr (by rw [e]; exact h)
  obtain ⟨k,hk⟩ := hh
  refine ⟨ps.length+k+2+umbral+16,?_⟩
  intro w hw
  obtain ⟨bs,len,te,eq⟩ := E18.Cinta.arbitrario hk w (by omega)
  let B := 2^(w+1)
  have gr : w+1<B := Nat.lt_two_pow_self
  refine ⟨bs,len,show umbral<B by omega,show 16<B by omega,?_⟩
  intro t ht
  have fm := cifras ps (w-ps.length-2)
  rw [←eq] at fm
  have hm : (bs.map entero).length=w := by simpa using len
  have hr : B=2^((bs.map entero).length+1) := by rw [hm]
  have small := cabe (R:=B) (by omega) fm.1
  rw [hm] at small
  have hx : (semillas B (bs.map entero) + B^w*t) % B^w = semillas B (bs.map entero) := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  have tail := Nat.le_mul_of_pos_right (B^w) ht
  have hv : (↑(2*q i*(p*p)) : Int) = 2*valorBits (bs.map entero) := by
    rw [fm.2,e,Nat.pow_two,Nat.mul_assoc]; simp
  unfold CierrePlano
  rw [len]
  exact ⟨te,hx,vuelta (fs:=bs.map entero) hr (by rw [hm]) (by omega) fm.1 hx
    (Nat.le_trans tail (Nat.le_add_left _ _)) hv⟩

def Logra (i p u : Nat) := ∃ r X bs, u<2^r ∧ 16<2^r ∧
      CierrePlano (motor P) (2*q i*(p*p)) (2^r) X bs

theorem exacto (ida : Ida) (vuelta : Vuelta) {i p : Nat} (hi : 0<i) (hp : 0<p)
    (u : Nat) : num P (q i*p^2) ↔ Logra P i p u := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := grande P vuelta hi hp h u
    obtain ⟨bs,_,a,b,t⟩ := hw w (Nat.le_refl w)
    exact ⟨w+1,_,bs,a,b,t 1 (by decide)⟩
  · rintro ⟨r,X,bs,_,hB,h⟩
    exact sonido P ida hi hp hB rfl h

theorem soloPares (ida : Ida) (vuelta : Vuelta) :
    (∀ i p, 0<i → 0<p → (Emite i p ↔ num P (q i*p^2))) ↔
    (∀ i p, 0<i → 0<p → ∀ u, Emite i p ↔ Logra P i p u) := by
  constructor
  · intro h i p hi hp u
    exact (h i p hi hp).trans (exacto P ida vuelta hi hp u)
  · intro h i p hi hp
    exact (h i p hi hp 0).trans (exacto P ida vuelta hi hp 0).symm

#print axioms sonido
#print axioms grande
#print axioms exacto
#print axioms soloPares
end E19.Puente
