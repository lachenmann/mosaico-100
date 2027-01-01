import Vuelta96

/-!
# Transporte del dato y máscara binaria de MOSAICO-96

Todas las listas empiezan por la cifra menos significativa. Las cantidades
que intervienen en el circuito se expresan en naturales. Las parejas (f,c)
usan enteros para coincidir con los tipos de Bloques y Vuelta.
-/
namespace Mosaico96.Enlace

/-- Suma geométrica de w unos en base R. -/
def unos (R : Nat) : Nat → Nat
  | 0 => 0
  | w+1 => 1 + R * unos R w

/-- Valor de la primera fila de X_b. -/
def semillas (R : Nat) : List Int → Nat
  | [] => 0
  | f :: fs => (4-2*f).toNat + R * semillas R fs

/-- Entero C con cifras 2c, incluida la cifra alta nula. -/
def palabra (R : Nat) : List (Int × Int) → Nat
  | [] => 0
  | (_, c) :: xs => 2*c.toNat + R * palabra R xs

theorem separacion {R r : Nat} (hr : R = 2^r) (hR : 1 < R) (C w : Nat) :
    (unos R (w+1) &&& C) = 0 ↔
    (C % R) % 2 = 0 ∧ (unos R w &&& (C / R)) = 0 := by
  have hdiv : (unos R (w+1) &&& C) / R = (unos R w &&& (C/R)) := by
    have hd : unos R (w+1) / R = unos R w := by
      rw [unos, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hR, Nat.zero_add]
    have hp : (unos R (w+1) &&& C) / R = (unos R (w+1) / R &&& (C/R)) := by
      rw [hr, Nat.and_div_two_pow]
    rw [hp, hd]
  have hmod : (unos R (w+1) &&& C) % R = (C % R) % 2 := by
    have hm : unos R (w+1) % R = 1 := by
      rw [unos, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hR]
    have hp : (unos R (w+1) &&& C) % R = (unos R (w+1) % R &&& (C%R)) := by
      rw [hr, Nat.and_mod_two_pow]
    rw [hp, hm, Nat.one_and_eq_mod_two]
  constructor
  · intro h
    rw [h, Nat.zero_div] at hdiv
    rw [h, Nat.zero_mod] at hmod
    exact ⟨hmod.symm, hdiv.symm⟩
  · rintro ⟨h0, h1⟩
    have hv := Nat.mod_add_div (unos R (w+1) &&& C) R
    rw [hdiv, hmod, h0, h1, Nat.mul_zero, Nat.add_zero] at hv
    exact hv.symm

/-- De la máscara y la cota se recuperan las mitades de las cifras. -/
theorem descomponer {R r C : Nat} {fs : List Int}
    (hr : R = 2^r) (hR : 1 < R) (hb : binaria fs)
    (hC : C < R^(fs.length-1)) (hm : (unos R fs.length &&& C) = 0) :
    ∃ xs : List (Int × Int), xs.map Prod.fst = fs ∧
        admisibles R xs ∧ palabra R xs = C := by
  induction fs generalizing C with
  | nil =>
    simp at hC
    exact ⟨[], rfl, trivial, hC.symm⟩
  | cons f fs ih =>
    rw [binaria] at hb
    rw [List.length_cons, Nat.add_sub_cancel] at hC
    rw [List.length_cons, separacion hr hR] at hm
    have htail : C / R < R^(fs.length-1) := by
      apply (Nat.div_lt_iff_lt_mul (by omega)).2
      rw [← Nat.pow_succ]
      exact Nat.lt_of_lt_of_le hC (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨xs, hfs, ha, hc⟩ := ih hb.2.2 htail hm.2
    let c := C % R / 2
    have hh : 2 * c = C % R := by
      dsimp [c]
      omega
    have hlow := Nat.mod_lt C (show 0 < R by omega)
    refine ⟨(f,(c:Int))::xs, ?_, ?_, ?_⟩
    · simp [hfs]
    · rw [admisibles]
      refine ⟨hb.1, by omega, ?_, ha⟩
      intro he
      rw [he,List.map_nil] at hfs
      rw [← hfs,List.length_nil,Nat.pow_zero] at hC
      rw [show C = 0 by omega, Nat.zero_mod] at hh
      exact ⟨hb.2.1 hfs.symm,by omega⟩
    · rw [palabra, Int.toNat_natCast, hc, hh, Nat.mod_add_div]

/-- Todo transporte admisible respeta la máscara y la cota estricta. -/
theorem componer {R r : Nat} {xs : List (Int × Int)}
    (hr : R = 2^r) (hR : 1 < R) (ha : admisibles R xs) :
    palabra R xs < R^(xs.length-1) ∧
    (unos R xs.length &&& palabra R xs) = 0 := by
  induction xs with
  | nil => simp [palabra, unos]
  | cons a xs ih =>
    obtain ⟨f, c⟩ := a
    rw [admisibles] at ha
    obtain ⟨_, hc, ht, ha⟩ := ha
    obtain ⟨hb, hm⟩ := ih ha
    have hl : 2*c.toNat < R := by omega
    have hdiv : palabra R ((f,c)::xs) / R = palabra R xs := by
      rw [palabra, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hl, Nat.zero_add]
    rw [List.length_cons, Nat.add_sub_cancel]
    constructor
    · by_cases h : xs = []
      · rw [h, (ht h).2]
        simp [palabra]
      have hp : xs.length ≠ 0 := by simpa using h
      have hd : palabra R ((f,c)::xs) < R^(xs.length-1) * R :=
        (Nat.div_lt_iff_lt_mul (by omega)).1 (hdiv.symm ▸ hb)
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_one_add_one hp] at hd
      exact hd
    · rw [separacion hr hR, hdiv]
      refine ⟨?_,hm⟩
      rw [palabra, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
      omega

/-- El residuo entero de Bloques es la primera fila menos (ρ−1)C. -/
theorem identidad_residuo {R ρ : Nat} {xs : List (Int × Int)}
    (hρ : 2*ρ = R) (ha : admisibles R xs) :
    residuo R xs =
      (semillas R (xs.map Prod.fst) : Int) - ((ρ:Int)-1) * (palabra R xs : Int) := by
  induction xs with
  | nil => simp [residuo, semillas, palabra]
  | cons a xs ih =>
    obtain ⟨f,c⟩ := a
    rw [admisibles] at ha
    obtain ⟨bf,bc,_,ha⟩ := ha
    have hR : (R:Int) = 2*(ρ:Int) := by omega
    have hf : ((4-2*f).toNat : Int) = 4 - 2*f := by omega
    have hc : (c.toNat : Int) = c := by omega
    rw [residuo, ih ha, List.map_cons, semillas, palabra]
    simp only [Int.natCast_add, Int.natCast_mul, hf, hc]
    grind

#print axioms descomponer
#print axioms componer
#print axioms identidad_residuo
end Mosaico96.Enlace

