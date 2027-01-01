import Puerto23
namespace E24.Forma
open E23.Sub E22.Cifras Mosaico96.Enlace

def cuenta (D : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x%D + cuenta D n (x/D)

variable {D a x n i : Nat}

theorem separaD {l h : Nat} (hr : D=2^a) (hl : l<D) (hx : parte (l+D*h) x) :
    x%D≤l ∧ parte h (x/D) := by
  let y := l+D*h-x
  have he : x+y=l+D*h := Nat.add_sub_of_le hx.1
  obtain ⟨h0,h1⟩ := (separa (x:=x) (y:=y) hr).mp hx.2
  have hu : x%D<D := Nat.mod_lt _ (by omega)
  have hv : y%D<D := Nat.mod_lt _ (by omega)
  have h2 : x%D+y%D<D := by
    have g := sinAcarreo (r:=a) (by simpa [←hr] using hu) (by simpa [←hr] using hv) h0
    rwa [←hr] at g
  have hd := congrArg (fun z => z%D) he
  change (x+y)%D=(l+D*h)%D at hd
  rw [Nat.add_mod x y D,Nat.mod_eq_of_lt h2,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl] at hd
  have ht : x/D+y/D=h := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<D by omega)
    rw [Nat.mul_add]
    have := Nat.mod_add_div x D
    have := Nat.mod_add_div y D
    omega
  refine ⟨by omega,?_⟩
  rw [←ht]
  exact ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left,h1]⟩

theorem limites (hr : D=2^a) (hd : 8≤D) (h : parte (unos D n) x) :
    cuenta D n x ≤ n ∧ (cuenta D n x=0 → x=0) ∧
    (cuenta D n x=n → x=unos D n) ∧
    (cuenta D n x+1=n → ∃ i<n, x+D^i=unos D n) := by
  induction n generalizing x with
  | zero =>
    have := h.1
    simp [unos] at this
    simp [cuenta,unos,this]
  | succ m ih =>
    rw [unos] at h ⊢
    obtain ⟨hl,hh⟩ := separaD hr (by omega) h
    obtain ⟨hm,h0,ht,hs⟩ := ih hh
    have e := Nat.mod_add_div x D
    rw [cuenta]
    refine ⟨by omega,?_,?_,?_⟩
    · intro hz
      rw [h0 (by omega),Nat.mul_zero] at e
      omega
    · intro hz
      rw [ht (by omega)] at e
      omega
    · intro hz
      by_cases hf : x%D=0
      · rw [ht (by omega)] at e
        exact ⟨0,by omega,by rw [Nat.pow_zero];omega⟩
      obtain ⟨i,hi,g⟩ := hs (by omega)
      refine ⟨i+1,by omega,?_⟩
      rw [Nat.pow_succ',←g,Nat.mul_add]
      omega

theorem completo (hd : 8≤D) (k : Nat) : cuenta D k (unos D k)=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cuenta,unos,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (show 1<D by omega),Nat.zero_add,Nat.mod_eq_of_lt (show 1<D by omega),ih]
    omega

theorem nada (k : Nat) : cuenta D k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cuenta,ih]

theorem faltante (hr : D=2^a) (hd : 8≤D) (hi : i<n) :
    cuenta D n (unos D n-D^i) + 1 = n := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [unos,cuenta]
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.add_sub_cancel_left,Nat.mul_mod_right,Nat.mul_div_cancel_left _ (by omega)]
      rw [completo hd];omega
    | succ i =>
      have hi : i<m := by omega
      have gt := (alto hd hr hi).1
      have ge := Nat.mul_le_mul_left D gt
      rw [Nat.pow_succ',show 1+D*unos D m-D*D^i=1+D*(unos D m-D^i) by rw [Nat.mul_sub];omega,
          Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt (show 1<D by omega),Nat.zero_add,Nat.mod_eq_of_lt (show 1<D by omega)]
      have := ih hi
      omega

#print axioms separaD
#print axioms limites
#print axioms faltante
end E24.Forma
