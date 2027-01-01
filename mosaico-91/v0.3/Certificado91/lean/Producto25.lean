import Cajas25
namespace E25.Producto
open E25.Arrastre E25.Cajas
set_option maxHeartbeats 800000

def conv (a : Nat → Nat) : Nat → Nat → Nat
  | x,0 => x%radix*a 0
  | x,j+1 => x%radix*a (j+1) + conv a (x/radix) j

theorem siguiente (a : Nat → Nat) (j : Nat) :
    pref a (j+1)=pref a j + radix^j*a j := by rw [pref]

theorem prefConv (a : Nat → Nat) (x j : Nat) :
    pref (conv a x) (j+1) = x%radix*pref a (j+1) + radix*pref (conv a (x/radix)) j := by
  induction j with
  | zero => simp [pref,conv]
  | succ j ih =>
    rw [pref,ih,conv]
    rw [siguiente a (j+1),siguiente (conv a (x/radix)) j,Nat.pow_succ]
    grind

variable {a b : Nat → Nat} {v w : Nat}

theorem producto (h : Expansion v a) (x : Nat) : Expansion (x*v) (conv a x) := by
  intro n
  induction n generalizing x with
  | zero => exact ⟨x*v,by simp [pref]⟩
  | succ i ih =>
    obtain ⟨t,g⟩ := ih (x/radix)
    obtain ⟨s,e⟩ := h (i+1)
    refine ⟨x%radix*s+t,?_⟩
    rw [prefConv]
    calc
      _ = (x%radix+radix*(x/radix))*v := by rw [Nat.mod_add_div]
      _ = x%radix*v+radix*(x/radix*v) := by rw [Nat.add_mul,Nat.mul_assoc]
      _ = _ := by rw [g,e,Nat.pow_succ];grind

theorem suma (h : Expansion v a) (g : Expansion w b) :
    Expansion (v+w) (fun i => a i + b i) := by
  intro i
  have hp : pref (fun j => a j + b j) i=pref a i+pref b i := by
    induction i with
    | zero => simp [pref]
    | succ j ih => rw [pref,ih,siguiente a,siguiente b,Nat.mul_add];omega
  obtain ⟨r,hr⟩ := h i
  obtain ⟨s,hs⟩ := g i
  exact ⟨r+s,by rw [hp,Nat.mul_add];omega⟩

def pulso (k v i : Nat) := if i=k then v else 0

theorem impulso (k v : Nat) : Expansion (radix^k * v) (pulso k v) := by
  have hp (j : Nat) (h : j≤k) : pref (pulso k v) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pref,ih (by omega),pulso,ite_eq_right (show j≠k by omega)]
      simp
  have hh : pref (pulso k v) (k+1) = radix^k*v := by simp [pref,hp k (by omega),pulso]
  rw [← hh]
  exact expansion (fun i hi => by simp [pulso,show i≠k by omega])

theorem marcador (l : Nat) :
    Expansion (65537+radix^l) (fun j => pulso 0 65537 j + pulso l 1 j) := by
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.mul_one] using suma (impulso 0 65537) (impulso l 1)

def bruto (x y z : Nat → Nat) (l u v t j : Nat) :=
  conv x u j + conv y v j + conv z t j +
    conv (fun i => pulso 0 65537 i + pulso l 1 i) t j

theorem expansionTotal {x y z : Nat → Nat} {f : Nat} (hx : ∀ i, f≤i → x i=0)
    (hy : ∀ i, f≤i → y i=0) (hz : ∀ i, f≤i → z i=0) (l u v t : Nat) :
    Expansion (u*pref x f + v*pref y f + t*(65537+pref z f+radix^l)) (bruto x y z l u v t) := by
  have g := suma (suma (suma (producto (expansion hx) u) (producto (expansion hy) v))
      (producto (expansion hz) t)) (producto (marcador l) t)
  rw [show u*pref x f + v*pref y f + t*(65537+pref z f+radix^l)=
      u*pref x f+v*pref y f+t*pref z f+t*(65537+radix^l) by grind]
  exact g

#print axioms prefConv
#print axioms producto
#print axioms suma
#print axioms impulso
#print axioms expansionTotal
end E25.Producto
