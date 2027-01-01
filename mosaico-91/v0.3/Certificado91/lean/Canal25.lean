import Maximo25

namespace E25.Canal
open E25.Arrastre E25.Producto
open E22.Cifras E23.Sub E24.Filas E24.Forma Mosaico96.Enlace
variable {a f : Nat → Nat} {j i n x l r : Nat}
set_option maxHeartbeats 900000

structure Fila (a : Nat → Nat) (n j l : Nat) (f : Nat → Nat) : Prop where
  baja : a j=l
  altos : ∀ i<n, a (j-(i+1))=8*f i

theorem nulo (a : Nat → Nat) (j : Nat) : conv a 0 j=0 := by
  induction j with
  | zero => simp [conv]
  | succ j h => simp [conv,h]

theorem altas (h : parte (unos radix n) x) (hj : n≤j)
    (g : ∀ i<n, a (j-i)=8*f i) :
    conv a x j = 8*dot radix n x f := by
  induction n generalizing x j f with
  | zero =>
    have := h.1
    simp [unos] at this
    simp [this,nulo,dot]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [unos] at h
      have hh := (separaD (D:=radix) (a:=23) (by decide) (by decide) h).2
      have e : ∀ i<n, a (j-i)=8*sig f i := by
        intro i hi
        simpa [sig] using g (i+1) (by omega)
      have f0 : a (j+1)=8*f 0 := by simpa using g 0 (by omega)
      rw [conv,dot,f0,ih hh (by omega) e]
      grind

theorem evalua (h : parte (K radix n) x) (hj : n<j)
    (g : Fila a n j l f) :
    conv a x j=l*(x%radix)+8*alta radix n x f := by
  cases j with
  | zero => omega
  | succ j =>
    have hh := (separaD (D:=radix) (a:=23) (l:=7) (h:=unos radix n)
      (by decide) (by decide) h).2
    have he : ∀ i<n, a (j-i)=8*f i := by
      intro i hi
      simpa using g.altos i hi
    rw [conv,g.baja,Nat.mul_comm (x%radix) l,altas hh (by omega) he,alta]

theorem nada (n x : Nat) : alta radix n x (fun _ => 0)=0 := by
  unfold alta
  generalize x/radix=t
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [dot,show sig (fun _ => 0)=(fun _ => 0) from rfl,ih];simp

theorem todos (n x : Nat) : alta radix n x (fun _ => 1)=cuenta radix n (x/radix) := by
  unfold alta
  generalize x/radix=t
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [dot,show sig (fun _ => 1)=(fun _ => 1) from rfl,ih,cuenta];simp

theorem libre (h : parte (K radix n) x) (hj : n<j) (hl : j<l) :
    conv (fun i => pulso 0 65537 i + pulso l 1 i) x j=0 := by
  have g : Fila (fun i => pulso 0 65537 i + pulso l 1 i) n j 0 (fun _ => 0) := by
    constructor
    · simp [pulso,show j≠0 by omega,show j≠l by omega]
    · intro i hi
      simp [pulso,show j-(i+1)≠0 by omega,show j-(i+1)≠l by omega]
  rw [evalua h hj g,nada]
  simp

structure Tres (a b c : Nat → Nat) (n j : Nat) (sx sy sz : Nat)
    (f g h : Nat → Nat) : Prop where
  uno : Fila a n j sx f
  dos : Fila b n j sy g
  tres : Fila c n j sz h

theorem centroBruto {b c g h : Nat → Nat} {u v t sx sy sz : Nat}
    (hu : parte (K radix n) u) (hv : parte (K radix n) v) (ht : parte (K radix n) t)
    (hj : n<j) (hl : j<l) (d : Tres a b c n j sx sy sz f g h) :
    bruto a b c l u v t j =
      sx*(u%radix)+8*alta radix n u f +
      (sy*(v%radix)+8*alta radix n v g) +
      (sz*(t%radix)+8*alta radix n t h) := by
  rw [bruto,evalua hu hj d.uno,evalua hv hj d.dos,evalua ht hj d.tres,
     libre ht hj hl,Nat.add_zero]

#print axioms altas
#print axioms evalua
#print axioms nada
#print axioms todos
#print axioms libre
#print axioms centroBruto
end E25.Canal
