import Peso25

namespace E25.Cajas
open E25.Arrastre E25.Ventanas E23.Puerto
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
variable {a : Nat → Nat} {n f w : Nat}

theorem cotaPref (h : ∀ i, a i<radix) (n : Nat) : pref a n<radix^n := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    have e := Nat.mul_le_mul_left (radix^n) (show a n+1≤radix from h n)
    rw [Nat.mul_add,Nat.mul_one] at e
    rw [pref,Nat.pow_succ]
    omega

theorem agrega (a : Nat → Nat) {i n : Nat} (h : i≤n) :
    ∃ t, pref a n = pref a i + radix^i*t := by
  induction n with
  | zero =>
    have hi : i=0 := by omega
    exact ⟨0,by simp [hi]⟩
  | succ n ih =>
    by_cases e : i=n+1
    · exact ⟨0,by simp [e]⟩
    have hi : i≤n := by omega
    obtain ⟨t,ht⟩ := ih hi
    refine ⟨t+radix^(n-i)*a n,?_⟩
    rw [pref,ht,Nat.mul_add,Nat.add_assoc,← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le hi]

theorem expansion (h : ∀ i, n≤i → a i=0) : Expansion (pref a n) a := by
  intro i
  by_cases d : i≤n
  · exact agrega _ d
  have ne : n≤i := by omega
  have hh : pref a i = pref a n := by
    clear d
    induction i with
    | zero => rw [show n=0 by omega]
    | succ i ih =>
      by_cases e : i+1=n
      · rw [e]
      have hi : n≤i := by omega
      rw [pref,ih hi,h i hi,Nat.mul_zero,Nat.add_zero]
  exact ⟨0,by simp [hh]⟩

theorem inicio (a : Nat → Nat) (hf : 1≤f) : ∃ t, pref a f=a 0+8388608*t := by
  obtain ⟨t,e⟩ := agrega a hf
  exact ⟨t,by simpa [pref,radix] using e⟩

structure Columna (a : Nat → Nat) : Prop where
  ini : a 0=0
  cot : ∀ i, a i<radix

def arma (f w : Nat) (x y z : Nat → Nat) : Pesos :=
  ⟨23,524287,w,pref x f/65536,pref y f/65536,pref z f/131072,
    (pref marca f-49152)/65536⟩

variable {x y z : Nat → Nat}
theorem columnas (hx : Columna x) (hy : Columna y) (hz : Columna z)
    (hf : 1≤f) (w : Nat) :
    U (arma f w x y z) = pref x f ∧ E (arma f w x y z) = pref y f ∧
    S (arma f w x y z) = 65537+pref z f+2^w ∧ O (arma f w x y z) = pref marca f := by
  obtain ⟨i,hi⟩ := inicio x hf
  obtain ⟨j,hj⟩ := inicio y hf
  obtain ⟨k,hk⟩ := inicio z hf
  obtain ⟨l,hl⟩ := inicio marca hf
  rw [hx.ini] at hi
  rw [hy.ini] at hj
  rw [hz.ini] at hk
  rw [show marca 0=49152 by decide] at hl
  simp only [U,E,S,O,arma]
  omega

theorem mascara (hf : 22020097≤f) (x y z : Nat → Nat) (w : Nat) :
    Expansion (O (arma f w x y z)) marca := by
  obtain ⟨l,hl⟩ := inicio marca (show 1≤f by omega)
  rw [show marca 0=49152 by decide] at hl
  have h : O (arma f w x y z) = pref marca f := by
    simp only [O,arma];omega
  rw [h]
  apply expansion
  intro j hj
  unfold marca
  repeat' first | split | omega

theorem altura (hw : 23*f+5≤w) : 32*radix^f≤2^w := by
  have h := Nat.pow_le_pow_right (n:=2) (by decide) hw
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm] at h
  exact h

theorem rangoGen {p : Pesos} (hx : Columna x) (hy : Columna y) (hz : Columna z)
    (hf : 1≤f) (hw : 23*f+5≤w) (hp : p.a=23) (hn : p.n=524287) (pw : p.w=w)
    (u : U p = pref x f) (e : E p = pref y f) (s : S p = 65537+pref z f+2^w)
    (o : O p = pref marca f) : Rango p := by
  have a := altura hw
  have i := cotaPref hx.cot f
  have j := cotaPref hy.cot f
  have k := cotaPref hz.cot f
  have t := cotaPref cotas f
  have b1 := Nat.pow_le_pow_right (n:=radix) (by decide) hf
  rw [Nat.pow_one] at b1
  change 8388608≤radix^f at b1
  have wb : w≤b p := by simp [b,pw]
  have b2 := Nat.pow_le_pow_right (n:=2) (by decide) wb
  refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
  · rw [u,e,pw];omega
  · rw [s,pw];omega
  · rw [o];omega

theorem rango (hx : Columna x) (hy : Columna y) (hz : Columna z)
    (hf : 1≤f) (hw : 23*f+5≤w) : Rango (arma f w x y z) := by
  obtain ⟨u,e,s,o⟩ := columnas hx hy hz hf w
  exact rangoGen (p:=arma f w x y z) hx hy hz hf hw rfl rfl rfl u e s o

theorem constantes (x y z : Nat → Nat) :
    let p := arma 22020097 518520832 x y z
    b p=530579433 ∧ L p=2122317736 := by
  have h (f w : Nat) : b (arma f w x y z)=23*524287+w ∧
      L (arma f w x y z)=4*(23*524287+w)+4 := by
    exact ⟨rfl,rfl⟩
  exact h 22020097 518520832

#print axioms cotaPref
#print axioms agrega
#print axioms expansion
#print axioms columnas
#print axioms mascara
#print axioms rango
#print axioms constantes
end E25.Cajas
