import Integra25
namespace E26.Telescopio
open E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas E25.Cajas
open E25.Producto E25.Canal E25.Peso E25.Integra E25.Maximo E23.Puerto
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {A Q : Type} {p : Banco A Q}
noncomputable section

open Mosaico96.Enlace

def ancho (x y z : Nat → Nat) (j : Nat) :=
  x j+y j+z j+(pulso 0 65537 j + pulso 22544384 1 j)

theorem suma (x y : Nat → Nat) (u j : Nat) :
    conv (fun i => x i+y i) u j=conv x u j+conv y u j := by
  induction j generalizing u with
  | zero => simp [conv,Nat.mul_add]
  | succ j ih =>
    simp only [conv,ih,Nat.mul_add]
    omega

theorem junta (x y z : Nat → Nat) (u j : Nat) :
    bruto x y z 22544384 u u u j=conv (ancho x y z) u j := by
  have h := suma (fun i => x i + y i + z i)
    (fun i => pulso 0 65537 i + pulso 22544384 1 i) u j
  rw [suma (fun i => x i + y i) z,suma x y] at h
  exact h.symm

theorem bajo {t : Nat} (h : t<radix) (m : Nat) :
    (t+radix*m)%radix=t ∧ (t+radix*m)/radix=m := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,Nat.add_mul_div_left _ _ (by decide : 0<radix),
      Nat.div_eq_of_lt h,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem unosCota {n j : Nat} (a F : Nat → Nat)
    (mono : ∀ i, i≤n → F i≤F n)
    (inc : ∀ i, i<n → i≤j → a (j-i)+F i ≤ F (i+1)) :
    conv a (unos radix n) j + F 0 ≤ F n := by
  induction n generalizing j F with
  | zero => rw [unos,E25.Canal.nulo,Nat.zero_add];exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨hb,hq⟩ := bajo (t:=1) (by decide) (unos radix n)
    rw [unos]
    have h := inc 0 (by omega) (by omega)
    rw [Nat.sub_zero] at h
    cases j with
    | zero =>
      rw [conv,hb,Nat.one_mul]
      exact Nat.le_trans h (mono 1 (by omega))
    | succ j =>
      rw [conv,hb,Nat.one_mul,hq]
      have hr := ih (j:=j) (F:=fun i => F (i+1))
        (fun i hi => mono _ (by omega)) (fun i h₁ h₂ => by
          simpa only [Nat.succ_sub_succ_eq_sub] using inc (i+1) (by omega) (by omega))
      omega

theorem cota {n j : Nat} (a F : Nat → Nat)
    (mono : ∀ i, i≤n → F i≤F n)
    (inc : ∀ i, 0<i → i≤n → i≤j → a (j-i)+F (i-1) ≤ F i) :
    conv a (K radix n) j ≤ 7*a j+F n := by
  obtain ⟨hb,hq⟩ := bajo (t:=7) (by decide) (unos radix n)
  rw [K]
  cases j with
  | zero => rw [conv,hb];omega
  | succ j =>
    rw [conv,hb,hq]
    have hi := unosCota (j:=j) a F mono (fun i h₁ h₂ => by
      simpa only [Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel,Nat.sub_zero] using inc (i+1) (by omega) (by omega) (by omega))
    omega

def anchoMax (j i : Nat) : Nat :=
  16*i+(if j≤i then 65537 else 0)+(if 524288<j ∧ j≤i+524288 then 4194307 else 0)

def Borde (a : Nat → Nat) :=
  a 0≤65537 ∧ a 524288≤4194307 ∧ ∀ j, j≠0 → j≠524288 → a j≤16

theorem todos {a : Nat → Nat} (h : Borde a) (j : Nat) :
    conv a (K radix 524287) j ≤ 42402024 := by
  obtain ⟨h0,h1,hh⟩ := h
  have m : ∀ i, i≤524287 → anchoMax j i ≤ anchoMax j 524287 := by
    intro i hi
    unfold anchoMax
    repeat' first | omega | split
  have b := cota (n:=524287) (j:=j) a (anchoMax j) m (by
    intro i hi hn hj
    by_cases e : j-i=0
    · rw [e]
      simp only [anchoMax,ite_eq_left (show j≤i by omega),ite_eq_right (show ¬j≤i-1 by omega),
        ite_eq_right (show ¬(524288<j ∧ j≤i-1+524288) by omega),
        ite_eq_right (show ¬(524288<j ∧ j≤i+524288) by omega)]
      omega
    by_cases f : j-i=524288
    · rw [f]
      simp only [anchoMax,ite_eq_right (show ¬j≤i by omega),ite_eq_right (show ¬j≤i-1 by omega),
        ite_eq_right (show ¬(524288<j ∧ j≤i-1+524288) by omega),
        ite_eq_left (show 524288<j ∧ j≤i+524288 by omega)]
      omega
    have ha := hh _ e f
    unfold anchoMax
    repeat' first | omega | split)
  have hsmall : a j≤4194307 := by
    by_cases e : j=0
    · rw [e];omega
    by_cases f : j=524288
    · rw [f];omega
    have := hh j e f
    omega
  have hf : anchoMax j 524287 ≤ 12648436 := by unfold anchoMax;split <;> split <;> decide
  omega

#print axioms suma
#print axioms junta
#print axioms unosCota
#print axioms cota
#print axioms todos
end
end E26.Telescopio
