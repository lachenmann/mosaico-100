import Std

namespace H11.Calendario

theorem factorDeDos (k a b : Nat) (h : a*b = 2^k) : ∃ d, a = 2^d := by
  induction k generalizing a b with
  | zero =>
    have hab : a*b = 1 := by simpa using h
    have ha := Nat.le_of_dvd (by decide : 0 < 1) (show a ∣ 1 from ⟨b, hab.symm⟩)
    exact ⟨0, by cases a <;> simp_all⟩
  | succ k ih =>
    have h' : a*b = 2*2^k := by simpa [Nat.pow_succ, Nat.mul_comm] using h
    have he : a % 2 = 0 ∨ b % 2 = 0 := by
      by_cases ha : a%2=0
      · exact Or.inl ha
      · by_cases hb : b%2=0
        · exact Or.inr hb
        · have ha1 : a%2=1 := by omega
          have hb1 : b%2=1 := by omega
          have hh := congrArg (· % 2) h'
          change a*b%2=(2*2^k)%2 at hh
          rw [Nat.mul_mod a b,ha1,hb1] at hh
          simp at hh
    rcases he with ha | hb
    · have eq : a = 2*(a/2) := by omega
      have hh : 2*((a/2)*b) = 2*2^k := by
        rw [← Nat.mul_assoc, ← eq, h']
      obtain ⟨d,hd⟩ := ih (a/2) b (Nat.mul_left_cancel (by decide) hh)
      exact ⟨d+1, by calc
        a = 2*(a/2) := eq
        _ = 2*2^d := by rw [hd]
        _ = 2^(d+1) := by simp [Nat.pow_succ,Nat.mul_comm]⟩
    · have eq : b = 2*(b/2) := by omega
      have hh : 2*(a*(b/2)) = 2*2^k := by
        calc
          _ = a*(2*(b/2)) := by ac_rfl
          _ = a*b := by rw [← eq]
          _ = _ := h'
      exact ih a (b/2) (Nat.mul_left_cancel (by decide) hh)

theorem periodo (B d u : Nat) (bd : B=2^d) (size : 4≤B)
    (cover : (2^u)%(B-1) = 1) : d ∣ u := by
  have dpos : 0<d := by
    cases d <;> simp_all
  have large : 1<B-1 := by omega
  have modB : B%(B-1)=1 := by
    have ee : B = 1 + (B-1)*1 := by omega
    calc
      _ = (1+(B-1)*1)%(B-1) := congrArg (· % (B-1)) ee
      _ = 1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt large]
  have basepow (q : Nat) : B^q%(B-1)=1 := by
    rw [Nat.pow_mod,modB, Nat.one_pow,Nat.mod_eq_of_lt large]
  have split : 2^u = B^(u/d) * 2^(u%d) := by
    calc
      2^u = 2^(d*(u/d)+u%d) := congrArg (2^·) (Nat.div_add_mod u d).symm
      _ = B^(u/d) * 2^(u%d) := by rw [Nat.pow_add,Nat.pow_mul,←bd]
  have smaller : (2:Nat)^(u%d)<B-1 := by
    have rr := Nat.mod_lt u dpos
    have hle := Nat.pow_le_pow_right (by decide : 0<2) (show u%d+1≤d by omega)
    rw [Nat.two_pow_succ,←bd] at hle
    omega
  have ev : (2:Nat)^(u%d)=1 := by
    rw [split,Nat.mul_mod,basepow,Nat.one_mul,Nat.mod_mod,Nat.mod_eq_of_lt smaller] at cover
    exact cover
  have remzero : u%d=0 := by
    by_cases hn : u%d=0
    · exact hn
    · have hh := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<u%d by omega)
      rw [ev] at hh
      omega
  exact ⟨u/d,by simpa [remzero] using (Nat.div_add_mod u d).symm⟩

theorem calendarioReal (B N T R Q k : Nat) (size : 4≤B) (ht : 0<T)
    (split : N=B*T) (rect : R*(B-1)=N-1) (divides : 2^k=N*Q) :
    ∃ d h : Nat, 2≤d ∧ 0<h ∧ B=2^d ∧ N=B^h ∧ T=B^(h-1) := by
  obtain ⟨u,hu⟩ := factorDeDos k N Q divides.symm
  obtain ⟨d,hd⟩ := factorDeDos u B T (split.symm.trans hu)
  have d2 : 2≤d := by
    cases d with
    | zero => simp_all
    | succ i => cases i <;> simp_all
  have nt : 0<N := split ▸ Nat.mul_pos (by omega) ht
  have rmod : 2^u % (B-1)=1 := by
    have er : N=1+(B-1)*R := by rw [Nat.mul_comm,rect]; omega
    rw [←hu,er,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h,hh⟩ := periodo B d u hd size rmod
  have nh : N=B^h := by rw [hu,hh,Nat.pow_mul,←hd]
  have lower : B≤N := Nat.le_of_dvd nt ⟨T,split⟩
  cases h with
  | zero =>
    have : N=1 := by simpa using nh
    omega
  | succ i =>
    refine ⟨d,i+1,d2,by omega,hd,nh,?_⟩
    have val : B*T = B*(B^i) := by
      calc B*T = N := split.symm
           _ = B^(i+1) := nh
           _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
    simpa using Nat.mul_left_cancel (show 0<B by omega) val

#print axioms factorDeDos
#print axioms periodo
#print axioms calendarioReal
end H11.Calendario
