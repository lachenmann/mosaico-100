import Control24
namespace E24.Color
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Filas E24.Control
variable {A Q : Type}

def g (x y : Nat) := if x%2=0 then (if y%2=0 then 0 else 12)
    else (if y%2=0 then 10 else 3)

theorem tabla (x y : Nat) :
    g x y ≤ 12 ∧ (g x y*3/8)%2=x%2 ∧
    (g x y*5/8)%2=y%2 ∧ (g x y*7/8)%2=0 := by
  unfold g
  split <;> split <;> omega

def peso (p : Banco A Q) (f : Nat → Nat) (i : Nat) :=
  f (ord (D p) p.n i)%2
def bajo (p : Banco A Q) (f : Nat → Nat) :=
  g (f (sem (D p) p.n false)) (f (sem (D p) p.n true))
def bit (p : Banco A Q) (k : Nat) (f : Nat → Nat) (x : Nat) :=
  (marca (D p) k x (peso p f) + bajo p f * (x % D p) / 8)%2

variable {p : Banco A Q} {k x : Nat} {f : Nat → Nat}

theorem bajoCero (hl : ∀ b, f (sem (D p) p.n b)=0) : bajo p f=0 := by
  rw [bajo,hl,hl]
  rfl

theorem leeBit (h : Datos p k) (hf : f 0=0)
    (hv : (codigo p).valida x) : bit p k f x=f x%2 := by
  obtain ⟨t,hx⟩ := hv
  have hd := h.hd
  have hg := tabla (f (sem (D p) p.n false)) (f (sem (D p) p.n true))
  change bajo p f ≤ 12 ∧ _ at hg
  obtain ⟨_,g0,g1,g7⟩ := hg
  cases hx with
  | cero => simp [bit,Filas.vacia,hf]
  | sem b =>
    have hb : resto b≤4 := by cases b <;> decide
    have he : (sem (D p) p.n b)%D p = 7-resto b := by
      rw [sem,show K (D p) p.n-resto b=(7-resto b)+D p*Mosaico96.Enlace.unos (D p) p.n by unfold K;omega,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 7-resto b<D p by omega)]
    have hm : marca (D p) k (sem (D p) p.n b) (peso p f)=0 := by
      rw [h.hk]
      exact Filas.origen h.hd _ _ _
    rw [bit,hm,Nat.zero_add,he]
    cases b
    · exact g0
    · exact g1
  | @ord i t hi ht hne =>
    have he : ord (D p) p.n i%D p=7 := by
      have ge := Nat.mul_le_mul_left (D p) (alto hd (D:=D p) (a:=p.a) rfl hi).1
      rw [ord,K,Nat.pow_succ',show 7+D p*Mosaico96.Enlace.unos (D p) p.n-D p*D p^i=
          7+D p*(Mosaico96.Enlace.unos (D p) p.n-D p^i) by rw [Nat.mul_sub];omega,
          Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show 7<D p by omega)]
    have hx : i<k := habil_lt h ⟨_,ht,hne⟩
    have hm : marca (D p) k (ord (D p) p.n i) (peso p f)=f (ord (D p) p.n i)%2 := by
      rw [h.hk,antes (D:=D p) (a:=p.a) rfl hd hx,peso,h.hk,Nat.mod_mod]
    rw [bit,he,hm,Nat.add_mod,Nat.mod_mod]
    rw [show (bajo p f*7/8)%2=0 from g7,Nat.add_zero,Nat.mod_mod]

theorem distingue {T : Type} (z x y : T) :
    (∀ t : T → Nat, t z=0 → t x%2=t y%2) ↔ x=y := by
  classical
  constructor
  · intro h
    by_cases hx : x=z
    · apply Classical.byContradiction
      intro ne
      have hy : y≠z := by intro he; exact ne (hx.trans he.symm)
      have := h (fun a => if a=y then 1 else 0) (by simp [Ne.symm hy])
      simp [ne] at this
    · apply Classical.byContradiction
      intro ne
      have := h (fun a => if a=x then 1 else 0) (by simp [Ne.symm hx])
      simp [Ne.symm ne] at this
  · intro he t _
    rw [he]

#print axioms tabla
#print axioms bajoCero
#print axioms leeBit
#print axioms distingue
end E24.Color
