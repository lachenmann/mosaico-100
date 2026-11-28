import PrefijoEnlace

namespace H2.Conservacion
open H100.Circuito H12.Prefijo H12.Aristas

def acum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => acum n f + f n

theorem congrAcum {n : Nat} {f g : Nat → Int} (h : ∀ i<n, f i=g i) : acum n f=acum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [acum, ih (fun i hi => h i (by omega)),h n (by omega)]

theorem sumaAcum (f g : Nat → Int) (n : Nat) :
    acum n (fun i => f i+g i)=acum n f+acum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [acum,ih]; omega

theorem mulAcum (b : Int) (f : Nat → Int) (n : Nat) :
    acum n (fun i => b*f i)=b*acum n f := by
  induction n with
  | zero => simp [acum]
  | succ n ih => simp only [acum,ih,Int.mul_add]

theorem pulso (n j : Nat) (x : Int) :
    acum n (fun i => if i=j then x else 0) = if j<n then x else 0 := by
  induction n with
  | zero => simp [acum]
  | succ n ih =>
    simp only [acum,ih]
    split <;> split <;> split <;> first | omega | rfl

def peso (v : Nat → Int) (xs : List Nat) := (xs.map v).sum

private theorem agrega (v : Nat → Int) (k : Nat → Nat) (n : Nat) (xs : List Nat) :
    peso v (xs.filter (fun j => k j < n+1)) =
    peso v (xs.filter (fun j => k j < n)) + peso v (xs.filter (fun j => k j == n)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : k a<n
    · have ne : k a≠n := by omega
      simp [peso,ha,ne,show k a<n+1 by omega] at ih ⊢
      omega
    · by_cases hb : k a=n
      · simp [peso,hb] at ih ⊢
        omega
      · have hc : ¬k a<n+1 := by omega
        simpa [peso,List.filter_cons,ha,hb,hc] using ih

theorem particiones (v : Nat → Int) (k : Nat → Nat) (xs : List Nat) (n : Nat)
    (h : ∀ j ∈ xs, k j < n) :
    acum n (fun t => peso v (xs.filter (fun j => k j == t))) = peso v xs := by
  have pref (u : Nat) : acum u (fun t => peso v (xs.filter (fun j => k j == t))) =
      peso v (xs.filter (fun j => k j<u)) := by
    induction u with
    | zero =>
      have z : xs.filter (fun j => decide (k j<0))=[] := List.filter_eq_nil_iff.mpr (by simp)
      rw [z]; rfl
    | succ u ih => rw [acum,ih,agrega]
  rw [pref]
  have eq : xs.filter (fun j => decide (k j<n)) = xs := List.filter_eq_self.mpr (by simpa using h)
  rw [eq]

abbrev fila (σ : String → Int) (i : Nat) : Prop :=
  V σ (salidasJSON.leer i).1 = V σ (salidasJSON.leer i).2

theorem infiereParticion (σ : String → Int) (h : ∀ i<217, i≠3 → fila σ i) : fila σ 3 := by
  have form (i : Nat) (hi : i<217) (hne : i≠3) :
      (extremosPrefijo i).1.eval σ = (extremosPrefijo i).2.eval σ := by
    obtain ⟨ha,hb⟩ := lados σ i (by omega)
    exact ha.trans ((h i hi hne).trans hb.symm)
  have tam : V σ 3=b σ*V σ 4 := by
    simpa [extremosPrefijo,N,T,b] using form 0 (by decide) (by decide)
  have rect : V σ 5*(b σ-1)=V σ 3-1 := by
    simpa [extremosPrefijo,R,N,uno,b] using form 1 (by decide) (by decide)
  have flujo (l : Nat) (hl : l<213) :
      total σ (desde l)+(if l=211 then V σ 4 else 0) =
      b σ*total σ (hacia l)+(if l=0 then 1 else 0) := by
    have z := form (l+4) (by omega) (by omega)
    have eq : extremosPrefijo (l+4)=H12.Prefijo.control l := by
      simp [extremosPrefijo,show l+4<217 by omega]
    rw [eq] at z
    by_cases a : l=211 <;> by_cases c : l=0 <;> simpa [H12.Prefijo.control,a,c,cero,uno,T,b] using z
  have lim (j : Nat) (hj : j ∈ ids) : (arista j).origen<213 ∧ (arista j).destino<213 := by
    have hz := List.all_eq_true.mp cotasTabla (arista j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
    simp only [acotada,Bool.and_eq_true,decide_eq_true_eq] at hz
    exact hz.1
  have s := congrAcum flujo
  rw [sumaAcum,sumaAcum,mulAcum,pulso,pulso] at s
  have ini := particiones (m σ) (fun j => (arista j).origen) ids 213 (fun j hj => (lim j hj).1)
  have fin := particiones (m σ) (fun j => (arista j).destino) ids 213 (fun j hj => (lim j hj).2)
  change acum 213 (fun t => total σ (desde t)) = total σ ids at ini
  change acum 213 (fun t => total σ (hacia t)) = total σ ids at fin
  rw [ini,fin] at s
  simp only [ite_eq_left (show 211<213 by decide),ite_eq_left (show 0<213 by decide)] at s
  have u : (b σ-1)*total σ ids = V σ 4-1 := by rw [Int.sub_mul,Int.one_mul]; omega
  have v : (b σ-1)*(V σ 5 - V σ 4) = V σ 4-1 := by
    rw [Int.mul_sub,Int.mul_comm (b σ-1) (V σ 5),rect,Int.sub_mul,Int.one_mul,←tam]; omega
  have nz : b σ-1≠0 := by unfold b; omega
  have res : total σ ids = V σ 5 - V σ 4 := by
    have z : (b σ-1)*(total σ ids-(V σ 5-V σ 4))=0 := by rw [Int.mul_sub,u,v]; omega
    rcases Int.mul_eq_zero.mp z with hz|hz <;> omega
  obtain ⟨ha,hb⟩ := lados σ 3 (by decide)
  apply ha.symm.trans
  apply Eq.trans _ hb
  simpa [extremosPrefijo,K,R,T] using res

#print axioms infiereParticion
end H2.Conservacion
