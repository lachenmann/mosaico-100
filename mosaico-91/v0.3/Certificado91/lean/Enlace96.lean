import Digitos96

/-!
# Enlace entre el transporte de MOSAICO-96 y las igualdades aritméticas

Los teoremas de lectura y construcción reciben el resto del selector complementario en la
primera fila y la escala ya reducida a potencias. No suponen que Q sea el
cociente del selector complementario en la dirección de lectura.
-/

namespace Mosaico96.Enlace

/-- Forma sin restas de la identidad que fija la máscara. -/
theorem geometrica {R : Nat} (hR : 1 < R) (w : Nat) :
    (R-1)*unos R w + 1 = R^w := by
  induction w with
  | zero => simp [unos]
  | succ w ih =>
    rw [unos, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (R-1) R,
        Nat.pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
    omega

theorem dimensiones {R t W G w : Nat}
    (hR : 1 < R) (hw : 0 < w) (hW : W = R^w)
    (h3 : R*t = W) (h5 : (R-1)*G = W-1) :
    t = R^(w-1) ∧ G = unos R w := by
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < R by omega)
    rw [h3, hW, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega)]
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < R-1 by omega)
    have hg := geometrica hR w
    omega

theorem cotas_semillas {R : Nat} {fs : List Int}
    (hR : 4 < R) (hb : binaria fs) : semillas R fs < R^fs.length := by
  induction fs with
  | nil => simp [semillas]
  | cons f fs ih =>
    rw [binaria] at hb
    have h := Nat.mul_le_mul_left R (ih hb.2.2)
    rw [Nat.mul_succ] at h
    rw [semillas, List.length_cons, Nat.pow_succ']
    omega

theorem resto_semillas {R W X cola : Nat} {fs : List Int}
    (hR : 4 < R) (hb : binaria fs) (hW : W = R^fs.length)
    (hx : X = semillas R fs + W*cola) : X % W = semillas R fs := by
  rw [hx, Nat.add_mul_mod_self_left, hW, Nat.mod_eq_of_lt (cotas_semillas hR hb)]

/-- Lectura de la palabra binaria a partir de las ecuaciones exteriores.
    G representa G_w. La positividad del margen de E08 se escribe C < t. -/
theorem lectura {R r ρ d C t W G X Q : Nat} {fs : List Int}
    (hR : 16 < R) (hr : R = 2^r) (hW : W = R^fs.length)
    (hd : 0 < d) (hn : fs ≠ []) (hb : binaria fs) (hx : X % W = semillas R fs)
    (h2 : d < ρ) (h3 : R*t = W) (h5 : (R-1)*G = W-1)
    (h7 : 2*ρ = R) (h8 : C < t) (h11 : X+d = W*Q+(ρ-1)*C)
    (hm : (G &&& C) = 0) : r = fs.length + 2 ∧ (d:Int) = 2*valorBits fs + 2 := by
  have hw : 0 < fs.length := by cases fs <;> simp_all
  obtain ⟨ht,hG⟩ := dimensiones (by omega) hw hW h3 h5
  rw [ht] at h8
  rw [hG] at hm
  obtain ⟨xs, hm', ha, hv⟩ := descomponer hr (by omega) hb h8 hm
  have hlen : xs.length = fs.length := by rw [← hm', List.length_map]
  have hne : xs ≠ [] := by
    intro he
    rw [he,List.length_nil] at hlen
    omega
  have hres : (d:Int) + residuo R xs =
      (R:Int)^xs.length * ((Q:Int) - ↑(X/W)) := by
    rw [identidad_residuo h7 ha, hm', hv, hlen, ← Int.natCast_pow, ← hW, ← hx]
    have hdiv : (X%W:Int) + (W:Int) * ↑(X/W) = (X:Int) := by
      exact_mod_cast Nat.mod_add_div X W
    have he : (X:Int) + d = (W:Int)*Q + ((ρ:Int)-1)*C := by
      have h := congrArg (fun a : Nat => (a:Int)) h11
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (show 1 ≤ ρ by omega),
                 Int.natCast_one] at h
      exact h
    rw [Int.mul_sub]
    omega
  have hval : ∀ ys : List (Int × Int), valor ys = valorBits (ys.map Prod.fst) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [valor, List.map_cons, valorBits, ih]
  have got := lectura_congruencia (r:=r) (by omega) (by rw [hr]) (by omega) hne ha hres
  rwa [hval, hm', hlen] at got

/-- Construcción para un selector complementario con cola positiva y el radio elegido
    en la prueba de completitud. El cociente propuesto es X / W. -/
theorem construccion {R ρ d t W G X : Nat} {fs : List Int}
    (hr : R = 2^(fs.length+2)) (hW : W = R^fs.length)
    (hw : 3 ≤ fs.length) (hb : binaria fs) (hd : (d:Int) = 2*valorBits fs + 2)
    (hx : X % W = semillas R fs) (hcola : W ≤ X)
    (h3 : R*t = W) (h5 : (R-1)*G = W-1) (h7 : 2*ρ = R) :
    ∃ C Q : Nat, 0 < C ∧ 0 < Q ∧ d < ρ ∧ C < t ∧
      X+d = W*Q+(ρ-1)*C ∧ (G &&& C) = 0 ∧ Q = X / W := by
  cases fs with
  | nil => simp at hw
  | cons f fs =>
    have hR : 16 < R := by
      rw [hr]
      apply Nat.lt_of_lt_of_le (show 16 < (2:Nat)^5 by decide)
      exact Nat.pow_le_pow_right (n:=2) (i:=5) (j:=(f::fs).length+2) (by decide) (by omega)
    have hn : fs ≠ [] := by intro he; simp [he] at hw
    obtain ⟨ht,hG⟩ := dimensiones (by omega) (by omega) hW h3 h5
    obtain ⟨c,xs,hc,hfs,ha,_,hres,_,hsmall⟩ :=
      Mosaico96.construccion hb hn (R:=(R:Int)) (by rw [hr]) hd
    have he : ((f,c)::xs).length = (f::fs).length := by
      exact (List.length_map _).symm.trans (congrArg List.length hfs)
    obtain ⟨hbound,hmask⟩ := componer hr (by omega) ha
    rw [he, ← ht] at hbound
    rw [he, ← hG] at hmask
    have hwp : 0 < W := by rw [hW]; exact Nat.pow_pos (by omega)
    have hq : 0 < X / W := by
      by_cases hz : X/W = 0
      · have h := Nat.mod_add_div X W
        rw [hz, Nat.mul_zero, Nat.add_zero] at h
        have hmod := Nat.mod_lt X hwp
        omega
      exact Nat.pos_of_ne_zero hz
    refine ⟨palabra R ((f,c)::xs), X / W, ?_, hq, by omega, hbound, ?_, hmask, rfl⟩
    · rw [palabra]
      omega
    · rw [identidad_residuo h7 ha, hfs, ← hx] at hres
      have heq : X%W + d = (ρ-1) * palabra R ((f,c)::xs) := by
        apply Int.ofNat_inj.mp
        rw [Int.natCast_add, Int.natCast_mul, Int.natCast_sub (by omega), Int.natCast_one]
        omega
      rw [← heq]
      have h := Nat.div_add_mod X W
      omega

#print axioms lectura
#print axioms construccion

/-- Realización estrictamente positiva de E02, E03, E05, E07, E08 y E11
    junto con la disjunción del primer bloque. G representa G_w.
    E01 y la relación de W con J se tratan fuera de este módulo. -/
def cumple (R W X d : Nat) : Prop :=
  ∃ ρ t G C Q gd gc : Nat,
    0 < ρ ∧ 0 < t ∧ 0 < G ∧ 0 < C ∧ 0 < Q ∧ 0 < gd ∧ 0 < gc ∧
    d + gd = ρ ∧ R*t = W ∧ (R-1)*G = W-1 ∧
    2*ρ = R ∧ C+gc = t ∧ X+d = W*Q+(ρ-1)*C ∧ (G &&& C) = 0

/-- La lectura vale para todo radio que sea potencia de dos y mayor que 16. -/
theorem necesario {R W X d r : Nat} {fs : List Int}
    (hR : 16 < R) (hr : R = 2^r) (hW : W = R^fs.length)
    (hd : 0 < d) (hn : fs ≠ []) (hb : binaria fs) (hx : X % W = semillas R fs)
    (h : cumple R W X d) : r = fs.length + 2 ∧ (d:Int) = 2*valorBits fs + 2 := by
  obtain ⟨ρ,t,G,C,Q,gd,gc,_,_,_,_,_,hgd,hgc,h2,h3,h5,h7,h8,h11,hm⟩ := h
  exact lectura hR hr hW hd hn hb hx (by omega) h3 h5 h7 (by omega) h11 hm

/-- El radio de completitud garantiza la existencia de todos los testigos
    de este bloque, incluidos ambos márgenes positivos. -/
theorem suficiente {R W X d : Nat} {fs : List Int}
    (hr : R = 2^(fs.length+2)) (hW : W = R^fs.length)
    (hw : 3 ≤ fs.length) (hb : binaria fs) (hx : X % W = semillas R fs)
    (hcola : W ≤ X) (hd : (d:Int) = 2*valorBits fs + 2) : cumple R W X d := by
  have hR : 16 < R := by
    rw [hr]
    apply Nat.lt_of_lt_of_le (show 16 < (2:Nat)^5 by decide)
    exact Nat.pow_le_pow_right (n:=2) (i:=5) (j:=fs.length+2) (by decide) (by omega)
  let ρ := 2^(fs.length+1)
  let t := R^(fs.length-1)
  let G := unos R fs.length
  have h3 : R*t = W := by
    dsimp [t]
    rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega), hW]
  have h5 : (R-1)*G = W-1 := by
    dsimp [G]
    have h := geometrica (R:=R) (by omega) fs.length
    omega
  have h7 : 2*ρ = R := by
    dsimp [ρ]
    rw [hr]
    exact Nat.pow_succ'.symm
  have hg : 0 < G := by
    dsimp [G]
    cases fs with
    | nil => simp at hw
    | cons f fs => rw [List.length_cons,unos]; omega
  obtain ⟨C,Q,hC,hQ,h2,h8,h11,hm,_⟩ :=
    construccion hr hW hw hb hd hx hcola h3 h5 h7
  exact ⟨ρ,t,G,C,Q,ρ-d,t-C,by omega,by omega,hg,hC,hQ,by omega,by omega,
         by omega,h3,h5,h7,by omega,h11,hm⟩

/-- Equivalencia del transporte al radio de completitud. Exige la primera
    fila binaria y una cola no nula, sin hipótesis sobre los acarreos. -/
theorem equivalencia {R W X d : Nat} {fs : List Int}
    (hr : R = 2^(fs.length+2)) (hW : W = R^fs.length)
    (hw : 3 ≤ fs.length) (hb : binaria fs) (hx : X % W = semillas R fs)
    (hcola : W ≤ X) (hd : 0 < d) :
    cumple R W X d ↔ (d:Int) = 2*valorBits fs + 2 := by
  have hR : 16 < R := by
    rw [hr]
    apply Nat.lt_of_lt_of_le (show 16 < (2:Nat)^5 by decide)
    exact Nat.pow_le_pow_right (n:=2) (i:=5) (j:=fs.length+2) (by decide) (by omega)
  have hn : fs ≠ [] := by intro h; simp [h] at hw
  exact ⟨fun h => (necesario hR hr hW hd hn hb hx h).2, suficiente hr hW hw hb hx hcola⟩

#print axioms necesario
#print axioms suficiente
#print axioms equivalencia

end Mosaico96.Enlace

