import Canal25

namespace E25.Diseno
open E17.Fichas E22.Cifras E23.Sub E23.Fiel E24.Control E24.Corto E24.Color
open E24.Forma E24.Filas E24.Puerta E25.Arrastre E25.Ventanas
open E25.Producto E25.Canal E25.Peso
set_option maxHeartbeats 1200000
variable {A Q : Type} {p : Banco A Q} {u v t k l : Nat} {x y z : Nat → Nat}

structure Tabla (p : Banco A Q) (k : Nat) (x y z : Nat → Nat) : Prop where
  uno : Tres x y z p.n (centro 1) 4194307 0 0 (fun _ => 1) (fun _ => 0) (fun _ => 0)
  dos : Tres x y z p.n (centro 2) 7 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)
  tres : Tres x y z p.n (centro 3) 0 0 0 (equil k (mal p)) (fun _ => 0) (fun _ => 0)
  cuatro : Tres x y z p.n (centro 4) 0 0 0 (equil k (unica p.L.length)) (fun _ => 0) (fun _ => 0)
  hor : ∀ i<19, Tres x y z p.n (centro (5+i)) 0
      (bajo p (tag (horizontal p) i ∘ (codigo p).e)) 0
      (equil k (peso p (tag (horizontal p) i ∘ (codigo p).o)))
      (equil k (peso p (tag (horizontal p) i ∘ (codigo p).e))) (fun _ => 0)
  ver : ∀ i<19, Tres x y z p.n (centro (24+i)) 0 0
      (bajo p (tag (vertical p) i ∘ (codigo p).s))
      (equil k (peso p (tag (vertical p) i ∘ (codigo p).n))) (fun _ => 0)
      (equil k (peso p (tag (vertical p) i ∘ (codigo p).s)))

theorem centros (h : Tabla p k x y z) (hd : D p=radix)
    (hn : p.n=524287) (hk : p.n=k+1) (hl : 22020096<l)
    (hu : parte (K radix p.n) u) (hv : parte (K radix p.n) v) (ht : parte (K radix p.n) t) :
    Centros p k u v t (bruto x y z l u v t) := by
  constructor
  · rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) h.uno,
       hd,Canal.todos,Canal.nada,Canal.nada]
    simp
  · rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) h.dos,hd]
    simp only [Canal.nada,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  · rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) h.tres,hd,← hk]
    simp only [Canal.nada,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  · rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) h.cuatro,hd,← hk]
    simp only [Canal.nada,Nat.zero_mul,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  · intro i hi
    rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) (h.hor i hi),
      Peso.par,hd,← hk,Canal.nada,Nat.mul_add 8]
    omega
  · intro i hi
    rw [centroBruto hu hv ht (by unfold centro;omega) (by unfold centro;omega) (h.ver i hi),
      Peso.par,hd,← hk,Canal.nada,Nat.mul_add 8]
    omega

#print axioms centros
end E25.Diseno
