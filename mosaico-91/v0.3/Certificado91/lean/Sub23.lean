import Puerto22
namespace E23.Sub
open E22.Cifras Mosaico96.Enlace

def K (D n : Nat) := 7+D*unos D n
def resto (b : Bool) : Nat := if b then 2 else 4
def sem (D n : Nat) (b : Bool) := K D n-resto b
def ord (D n i : Nat) := K D n-D^(i+1)

variable {D a n i : Nat}

theorem alto (hd : 8 ≤ D) (hr : D=2^a) (hi : i<n) :
    D^i ≤ unos D n ∧ (unos D n-D^i) &&& D^i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ m ih =>
    rw [unos]
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.add_sub_cancel_left]
      have h := Nat.mul_le_mul_right (unos D m) hd
      constructor
      · omega
      · simpa using (separa2 (b:=unos D m) (d:=0) (a:=0) (c:=1) hr (by omega) (by omega)).mpr ⟨by decide,by simp⟩
    | succ i =>
      obtain ⟨h,e⟩ := ih (i:=i) (by omega)
      rw [Nat.pow_succ']
      have h' := Nat.mul_le_mul_left D h
      rw [show 1+D*unos D m-D*D^i=1+D*(unos D m-D^i) by rw [Nat.mul_sub];omega]
      refine ⟨by omega,?_⟩
      simpa using (separa2 (b:=unos D m-D^i) (d:=D^i) (a:=1) (c:=0) hr
        (by omega) (by omega)).mpr ⟨by decide,e⟩

theorem base (hd : 8≤D) (hr : D=2^a) : K D n%8=7 := by
  have ha : 3≤a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hr ▸ hd : 8≤2^a)
  have h : 8 ∣ D := hr.symm ▸ Nat.pow_dvd_pow 2 ha
  unfold K
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem origen (hd : 8≤D) (hr : D=2^a) (n : Nat) (b : Bool) :
    parte (K D n) (sem D n b) ∧ sem D n b<K D n ∧
    K D n-sem D n b=resto b ∧ 0<sem D n b := by
  have h : resto b ≤ 4 ∧ 0<resto b := by cases b <;> decide
  have m : 7 ≤ K D n := by unfold K;omega
  have r : resto b<D := by omega
  unfold sem
  have e : K D n-(K D n-resto b)=resto b := by omega
  unfold parte
  rw [e]
  refine ⟨⟨by omega,?_⟩,by omega,rfl,by omega⟩
  rw [show K D n-resto b=7-resto b+D*unos D n by unfold K;omega]
  simpa using (separa2 (b:=unos D n) (d:=0) (a:=7-resto b) hr (by omega) r).mpr
    ⟨by cases b <;> decide,by simp⟩

theorem ficha (hd : 8≤D) (hr : D=2^a) (hi : i<n) :
    parte (K D n) (ord D n i) ∧ ord D n i<K D n ∧
    K D n-ord D n i=D^(i+1) ∧ 0<ord D n i := by
  obtain ⟨h,g⟩ := alto hd hr hi
  have p := Nat.mul_le_mul_left D h
  have e : D^(i+1)=D*D^i := Nat.pow_succ'
  have pos : 0<D^(i+1) := Nat.pow_pos (by omega)
  have m : D^(i+1)<K D n := by unfold K;omega
  unfold parte ord
  rw [show K D n-(K D n-D^(i+1))=D^(i+1) by omega]
  refine ⟨⟨by omega,?_⟩,by omega,rfl,by omega⟩
  rw [e,show K D n-D*D^i=7+D*(unos D n-D^i) by unfold K;rw [Nat.mul_sub];omega]
  simpa using (separa2 (b:=unos D n-D^i) (d:=D^i) (a:=7) (c:=0) hr
    (by omega) (by omega)).mpr ⟨by decide,g⟩

theorem indice (hr : D=2^a) (h : 8≤D) (i : Nat) :
    Nat.log2 (D^(i+1))/a-1=i := by
  have ha : 0<a := by cases a <;> simp_all
  rw [hr,← Nat.pow_mul,Nat.log2_two_pow,Nat.mul_div_cancel_left _ ha]
  omega

#print axioms alto
#print axioms base
#print axioms origen
#print axioms ficha
#print axioms indice
end E23.Sub
