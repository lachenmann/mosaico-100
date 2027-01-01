import Std
namespace Etapa15
def B : Nat → Nat
| 0 => 1
| i+1 => B i * ((B i)^2+1)
def q (i : Nat) := (B i)^2+1

theorem Bpos (i : Nat) : 0 < B i := by
  induction i with
  | zero => decide
  | succ i ih => exact Nat.mul_pos ih (Nat.succ_pos _)

theorem qpos (i : Nat) : 0 < q i := Nat.succ_pos _
theorem qdvd {i j : Nat} (h : i < j) : q i ∣ B j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change q i ∣ B j * q j
    by_cases h' : i = j
    · subst i
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem sep {i j : Nat} (hne : i ≠ j) : Nat.Coprime (q i) (q j) := by
  have aux (a b : Nat) (h : a < b) : Nat.Coprime (q a) (q b) := by
    let g := Nat.gcd (q a) (q b)
    have h1 : g ∣ (B b)^2 := Nat.dvd_trans (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (qdvd h) (by rw [Nat.pow_two]; exact Nat.dvd_mul_right _ _))
    have h2 : g ∣ (B b)^2+1 := Nat.gcd_dvd_right _ _
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right h1).mpr h2)
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · exact aux i j h
  · exact (aux j i h).symm

theorem noCuadrado (i t : Nat) : q i ≠ t^2 := by
  unfold q
  by_cases h : t ≤ B i
  · have := Nat.mul_le_mul h h
    simp only [Nat.pow_two]
    omega
  · have ht : B i + 1 ≤ t := by omega
    have hm := Nat.mul_le_mul ht ht
    have := Bpos i
    simp only [Nat.pow_two]
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hm
    omega

theorem unico {i j p r : Nat} (hp : 0<p) (hr : 0<r)
    (h : q i * p^2 = q j * r^2) : i=j ∧ p=r := by
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
      (Nat.eq_of_mul_eq_mul_left (qpos i) h)⟩
  let g := Nat.gcd p r
  let a := p / g
  let b := r / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hp
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have ep : g*a = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p r)
  have er : g*b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro hz; rw [hz,Nat.mul_zero] at er; omega)
  have h' : q i * a^2 = q j * b^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hg (n:=2))
    calc
      _ = q i * (g*a)^2 := by grind
      _ = q j * (g*b)^2 := by rw [ep,er,h]
      _ = _ := by grind
  have hd : b^2 ∣ q i := (hab.symm.pow 2 2).dvd_of_dvd_mul_right
    (show b^2 ∣ q i * a^2 by rw [h']; exact Nat.dvd_mul_left _ _)
  obtain ⟨t, ht⟩ := hd
  have hj : q j = t * a^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hb (n:=2))
    rw [ht] at h'
    grind
  have hti : t ∣ q i := ht.symm ▸ Nat.dvd_mul_left _ _
  have htj : t ∣ q j := hj.symm ▸ Nat.dvd_mul_right _ _
  have h1 := Nat.dvd_gcd hti htj
  rw [show Nat.gcd (q i) (q j) = 1 from sep hij] at h1
  rw [Nat.eq_one_of_dvd_one h1, Nat.mul_one] at ht
  exact False.elim (noCuadrado i b ht)

def Recibe (T : Nat → Nat → Prop) (v : Nat) :=
  ∃ i p, 0 < i ∧ 0 < p ∧ T i p ∧ v = q i * p^2

theorem dosProductos (T : Nat → Nat → Prop) {i p : Nat} (hi : 0<i) (hp : 0<p) :
    (∃ z d v : Nat, 0<z ∧ 0<d ∧ z=p*p ∧ d=(2*q i)*z ∧ d=2*v ∧ Recibe T v) ↔ T i p := by
  constructor
  · rintro ⟨z,d,v,_,_,hz,hd,hv,j,r,_,hr,hT,hvr⟩
    have he : q i * p^2 = q j * r^2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<2 by decide)
      calc
        _ = d := by rw [hd,hz]; grind
        _ = _ := by rw [hv,hvr]
    obtain ⟨rfl,rfl⟩ := unico hp hr he
    exact hT
  · intro ht
    exact ⟨p*p,(2*q i)*(p*p),q i*p^2,Nat.mul_pos hp hp,
      Nat.mul_pos (Nat.mul_pos (by decide) (qpos i)) (Nat.mul_pos hp hp),
      rfl,rfl,by grind,i,p,hi,hp,ht,rfl⟩

theorem cruce (f : Nat → Nat → Nat) (T : Nat → Prop)
    (h : ∀ a b : Nat, 0<a → 0<b → ∃ p r, 0<p ∧ 0<r ∧ f a p = f b r) :
    ¬ ((∃ a, 0<a ∧ ∀ p, 0<p → T (f a p)) ∧ (∃ b, 0<b ∧ ∀ r, 0<r → ¬ T (f b r))) := by
  rintro ⟨⟨a,ha,hA⟩,⟨b,hb,hB⟩⟩
  obtain ⟨p,r,hp,hr,he⟩ := h a b ha hb
  exact hB r hr (he ▸ hA p hp)

theorem unaSuma (T : Nat → Prop) :
    ¬ ((∃ a, 0<a ∧ ∀ p : Nat, 0<p → T (a+p)) ∧ (∃ b, 0<b ∧ ∀ r : Nat, 0<r → ¬ T (b+r))) :=
  cruce Nat.add T
      (fun a b ha hb => ⟨b,a,hb,ha,Nat.add_comm a b⟩)
theorem unProducto (T : Nat → Prop) :
    ¬ ((∃ a, 0<a ∧ ∀ p : Nat, 0<p → T (a*p)) ∧ (∃ b, 0<b ∧ ∀ r : Nat, 0<r → ¬ T (b*r))) :=
  cruce Nat.mul T
  (fun a b ha hb => ⟨b,a,hb,ha,Nat.mul_comm a b⟩)
#print axioms unico
#print axioms dosProductos
#print axioms unaSuma
#print axioms unProducto
end Etapa15
