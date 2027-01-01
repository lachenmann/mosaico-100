import Calendario
import Bloques

namespace H2.Mosaico
open H11.Calendario H11.Bloques

/-- Dos calendarios reciben su potencia de dos de una sola salida del módulo de bits. -/
theorem dimensiones (R W V J k t u a g f : Nat) (hR : 4≤R) (ht : 0<t) (hu : 0<u)
    (palabra : W=R*t) (ancho : V=W^40) (altura : J=V*u)
    (serieW : g*(R-1)=W-1) (serieV : f*(V-1)=J-1) (master : 2^k=J*a) :
    ∃ d w h, 2≤d ∧ 0<w ∧ 0<h ∧ R=2^d ∧ W=R^w ∧ J=V^h := by
  have wp : 0<W := palabra ▸ Nat.mul_pos (by omega) ht
  have wr : R≤W := Nat.le_of_dvd wp ⟨t,palabra⟩
  have vh : 4≤V := by
    rw [ancho]
    have z := Nat.pow_le_pow_right wp (show 1≤40 by decide)
    simp only [Nat.pow_one] at z; omega
  obtain ⟨_,h,_,hh,_,jh,_⟩ := calendarioReal V J u f a k vh hu altura serieV master
  have divW : 2^k=W*(W^39*u*a) := by
    rw [master,altura,ancho,show W^40=W^39*W from Nat.pow_succ ..]
    ac_rfl
  obtain ⟨d,w,dd,ww,rr,www,_⟩ := calendarioReal R W t g _ k hR ht palabra serieW divW
  exact ⟨d,w,h,dd,ww,hh,rr,www,jh⟩

def agrupa (J : Nat) (alto : Nat × Nat) : List (Nat × Nat) → Nat × Nat
  | [] => alto
  | (a,b)::s => agrupa J (alto.1*J+a,alto.2*J+b) s

/-- El bloque superior puede superar la base. Los límites solo se necesitan por debajo. -/
theorem disjAgrupada (k : Nat) (alto : Nat × Nat) (s : List (Nat × Nat))
    (rango : ∀ p∈s, p.1<2^k ∧ p.2<2^k) :
    ((agrupa (2^k) alto s).1 &&& (agrupa (2^k) alto s).2)=0 ↔
    (alto.1 &&& alto.2)=0 ∧ ∀ p∈s,(p.1 &&& p.2)=0 := by
  induction s generalizing alto with
  | nil => simp [agrupa]
  | cons p s ih =>
    obtain ⟨a,b⟩ := p
    rw [agrupa,ih _ (fun z hz => rango z (by simp [hz]))]
    obtain ⟨ha,hb⟩ := rango (a,b) (by simp)
    have sep := separa k a b alto.1 alto.2 ha hb
    simp only [Nat.mul_comm alto.1, Nat.mul_comm alto.2, Nat.add_comm _ a, Nat.add_comm _ b]
    rw [sep]
    simp only [List.mem_cons,forall_eq_or_imp]
    constructor
    · rintro ⟨⟨x,y⟩,z⟩; exact ⟨y,x,z⟩
    · rintro ⟨y,x,z⟩; exact ⟨⟨x,y⟩,z⟩

theorem cubreMaster (j k : Nat) (h : 2^j≤k) : (2^j : Nat) ∣ 2^k := by
  have le := suficientes j
  refine ⟨2^(k-j),?_⟩
  rw [←Nat.pow_add,show j+(k-j)=k by omega]

#print axioms dimensiones
#print axioms disjAgrupada
#print axioms cubreMaster
end H2.Mosaico
