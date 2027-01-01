import Borde21
namespace E22.Cifras
open Mosaico96.Enlace

def suma (R : Nat) : List Nat → Nat
  | [] => 0
  | u::us => u + R*suma R us

def parte (K u : Nat) := u≤K ∧ (u &&& (K-u))=0
def lista (K : Nat) (us : List Nat) := ∀ u∈us, parte K u
def comp (K R : Nat) (us : List Nat) := suma R (us.map (K-·))

variable {R r K x y a b c d N u : Nat} {us : List Nat}

theorem cero : parte K 0 := by simp [parte]
theorem cabeza : lista K (u::us) ↔ parte K u ∧ lista K us := List.forall_mem_cons

theorem separa (hr : R=2^r) :
    (x &&& y)=0 ↔ (x%R &&& y%R)=0 ∧ (x/R &&& y/R)=0 := by
  rw [hr,←Nat.and_mod_two_pow,←Nat.and_div_two_pow]
  constructor
  · intro h; simp [h]
  · rintro ⟨e,f⟩
    have p := Nat.mod_add_div (x &&& y) (2^r)
    rw [e,f,Nat.mul_zero,Nat.add_zero] at p
    exact p.symm

theorem separa2 (hr : R=2^r) (ha : a<R) (hc : c<R) :
    ((a+R*b) &&& (c+R*d))=0 ↔ (a &&& c)=0 ∧ (b &&& d)=0 := by
  rw [separa hr,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by omega),Nat.add_mul_div_left _ _ (by omega),
    Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hc,
    Nat.zero_add,Nat.zero_add]

theorem sinAcarreo (hx : x<2^r) (hy : y<2^r) (h : (x &&& y)=0) : x+y<2^r := by
  induction r generalizing x y with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ r ih =>
    rw [Nat.pow_succ] at hx hy ⊢
    obtain ⟨a,b⟩ := (separa (R:=2) (r:=1) rfl).mp h
    have t := ih (x:=x/2) (y:=y/2) (by omega) (by omega) b
    have hh : x%2+y%2<2 := by
      by_cases g : x%2+y%2<2
      · exact g
      rw [show x%2=1 by omega,show y%2=1 by omega] at a
      contradiction
    omega

theorem escribe (hr : R=2^r) (hk : K<R) (h : lista K us) :
    suma R us + comp K R us = K*unos R us.length ∧
    (suma R us &&& comp K R us)=0 := by
  induction us with
  | nil => simp [suma,comp,unos]
  | cons u us ih =>
    obtain ⟨⟨ha,hb⟩,hc⟩ := cabeza.mp h
    obtain ⟨e,f⟩ := ih hc
    change u+R*suma R us + ((K-u)+R*comp K R us) = K*(1+R*unos R us.length) ∧
      ((u+R*suma R us) &&& ((K-u)+R*comp K R us))=0
    rw [separa2 hr (by omega) (by omega),Nat.mul_add K 1,Nat.mul_one,
        Nat.mul_left_comm K R,←e,Nat.mul_add R]
    exact ⟨by omega,hb,f⟩

theorem lee (hr : R=2^r) (hk : K<R)
    (eq : x+y=K*unos R N) (dis : (x &&& y)=0) :
    ∃ us, us.length=N ∧ lista K us ∧ suma R us=x ∧ comp K R us=y := by
  induction N generalizing x y with
  | zero =>
    simp [unos] at eq
    exact ⟨[],rfl,by simp [lista],by simp [suma,eq],by simp [comp,suma,eq]⟩
  | succ N ih =>
    obtain ⟨a,b⟩ := (separa hr).mp dis
    have hx := Nat.mod_lt x (show 0<R by omega)
    have hy := Nat.mod_lt y (show 0<R by omega)
    have sm : x%R+y%R<R := by
      have g := sinAcarreo (r:=r) (by simpa [←hr] using hx) (by simpa [←hr] using hy) a
      rwa [←hr] at g
    rw [unos,Nat.mul_add K 1,Nat.mul_one,Nat.mul_left_comm K R] at eq
    have lo := congrArg (fun z => z%R) eq
    change (x+y)%R=(K+R*(K*unos R N))%R at lo
    rw [Nat.add_mod x y R,Nat.mod_eq_of_lt sm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk] at lo
    have hi : x/R+y/R=K*unos R N := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<R by omega)
      rw [Nat.mul_add]
      have e := Nat.mod_add_div x R
      have f := Nat.mod_add_div y R
      omega
    obtain ⟨us,hl,hc,hd,he⟩ := ih hi b
    have hh : K-x%R=y%R := by omega
    refine ⟨x%R::us,by simp [hl],cabeza.mpr ⟨⟨by omega,by rw [hh,a]⟩,hc⟩,?_,?_⟩
    · rw [suma,hd,Nat.mod_add_div]
    · change K-x%R+R*comp K R us=y
      rw [hh,he,Nat.mod_add_div]

theorem concat (R : Nat) (xs ys : List Nat) :
    suma R (xs++ys)=suma R xs+R^xs.length*suma R ys := by
  induction xs with
  | nil => simp [suma]
  | cons x xs ih =>
    rw [List.cons_append,suma,ih,suma,List.length_cons,Nat.pow_succ',Nat.mul_add,
      Nat.mul_assoc,Nat.add_assoc]

theorem desplaza (R w : Nat) (xs : List Nat) :
    suma R (List.replicate w 0 ++ xs)=R^w*suma R xs := by
  induction w with
  | zero => simp
  | succ w ih => rw [List.replicate_succ,List.cons_append,suma,ih,Nat.zero_add,Nat.pow_succ',Nat.mul_assoc]

#print axioms separa2
#print axioms sinAcarreo
#print axioms escribe
#print axioms lee
#print axioms concat
#print axioms desplaza
end E22.Cifras
