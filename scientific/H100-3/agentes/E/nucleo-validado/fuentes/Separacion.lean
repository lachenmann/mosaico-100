import A2Transporte

namespace H2.D

/-- Separa las dos ecuaciones de transporte usando el dígito de costura nulo. -/
theorem separa (R W K e p I c : Nat) (hw : W = R*K) (hWpos : 0<W)
    (he : e<R) (corta : c%W<K) (ec : I=e+W*p+(R-2)*c) :
    I%W = e+(R-2)*(c%W) ∧ I/W = p+(R-2)*(c/W) := by
  have leProd : (R-2)*(c%W) ≤ R*(c%W) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have lim : e+(R-2)*(c%W)<W := by
    have paso : R*(c%W+1) ≤ R*K := Nat.mul_le_mul_left R corta
    rw [Nat.mul_succ] at paso
    omega
  have des : I=e+(R-2)*(c%W)+W*(p+(R-2)*(c/W)) := calc
    I = e+W*p+(R-2)*(c%W+W*(c/W)) := by simpa only [Nat.mod_add_div] using ec
    _ = _ := by simp only [Nat.mul_add]; ac_rfl
  have partes := (Nat.mod_add_div I W).trans des
  have baja := congrArg (· % W) partes
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt I hWpos),
    Nat.mod_eq_of_lt lim] at baja
  rw [baja] at partes
  exact ⟨baja, Nat.mul_left_cancel hWpos (Nat.add_left_cancel partes)⟩

/-- Combinación de dos ecuaciones válidas, sin hipótesis de tamaño. -/
theorem junta (R W e p E P u v : Nat) (hl : E=e+(R-2)*u) (hh : P=p+(R-2)*v) :
    E+W*P=e+W*p+(R-2)*(u+W*v) := by
  rw [hl,hh]
  simp only [Nat.mul_add]
  ac_rfl

/-- Con las máscaras descompuestas, las dos palabras recuperan e y p. -/
theorem recupera (d w W K e p I c : Nat) (hd : 0<d)
    (hW : W=2^(d+1)*K) (hWpos : 0<W) (he : e<2^(d+1)) (hp : p<2^(d+1))
    (corta : c%W<K) (ec : I=e+W*p+(2^(d+1)-2)*c)
    (bloques : ∀ k ∈ [I%W,I/W], k &&& H11.Bloques.geometrica (2^(d+1)) w=k)
    (guardas : ∀ k ∈ [c%W,c/W], k &&& (2^d*H11.Bloques.geometrica (2^(d+1)) w)=0) :
    ∃ f g : Nat → Nat, (∀ i, i<w → f i≤1) ∧ (∀ i, i<w → g i≤1) ∧
       I%W=H11.Balance.pack (2^(d+1)) w f ∧ e=H11.Balance.pack 2 w f ∧
       I/W=H11.Balance.pack (2^(d+1)) w g ∧ p=H11.Balance.pack 2 w g := by
  obtain ⟨eqE,eqP⟩ := separa _ _ _ _ _ _ _ hW hWpos he corta ec
  obtain ⟨f,bf,ef,ev⟩ := (H2.A2.guardaTransporte d w e (I%W) hd he).mp
    ⟨bloques _ (by simp),c%W,eqE,guardas _ (by simp)⟩
  obtain ⟨g,bg,pg,pv⟩ := (H2.A2.guardaTransporte d w p (I/W) hd hp).mp
    ⟨bloques _ (by simp),c/W,eqP,guardas _ (by simp)⟩
  exact ⟨f,g,bf,bg,ef,ev,pg,pv⟩

#print axioms separa
#print axioms junta
#print axioms recupera
end H2.D
