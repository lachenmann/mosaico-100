import Balance
import Bloques
import Guardas

namespace H11.REGDigitos

open H11.Balance (pack)

/-- Extracción canónica del dígito del instante `i` desde un entero. -/
def digito (B X i : Nat) : Nat := X/B^i % B

theorem siguiente (B X i : Nat) : digito B X (i+1) = digito B (X/B) i := by
  simp only [digito, Nat.pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm B]

theorem reconstruye (B h X : Nat) (_hb : 0<B) (hx : X<B^h) :
    pack B h (digito B X) = X := by
  induction h generalizing X with
  | zero => simp [pack] at *; omega
  | succ h ih =>
    have bound : X/B<B^h := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ,Nat.mul_comm B] using hx)
    change digito B X 0 + B*pack B h (fun i => digito B X (i+1)) = X
    simp only [siguiente,ih (X/B) bound]
    simp [digito,Nat.mod_add_div]

theorem packEscalar (B h k : Nat) (f : Nat → Nat) :
    pack B h (fun i => k*f i) = k*pack B h f := by
  induction h generalizing f with
  | zero => simp [pack]
  | succ h ih =>
    simp only [pack,ih,Nat.mul_add]
    ac_rfl

theorem unidades (B h : Nat) : pack B h (fun _ => 1) = Bloques.geometrica B h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [pack,Bloques.geometrica,ih]

theorem rangoPack (B h : Nat) (f : Nat → Nat) (_hb : 0<B)
    (hf : ∀ i, i<h → f i<B) : pack B h f < B^h := by
  induction h generalizing f with
  | zero => simp [pack]
  | succ h ih =>
    have g := ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))
    have c := hf 0 (by omega)
    have bound := Nat.mul_le_mul_left B (Nat.succ_le_of_lt g)
    simp only [Nat.mul_succ] at bound
    rw [pack,Nat.pow_succ,Nat.mul_comm (B^h)]
    omega

theorem cifraPack (B h : Nat) (f : Nat → Nat) (hb : 0<B)
    (hf : ∀ i, i<h → f i<B) : ∀ i, i<h → digito B (pack B h f) i = f i := by
  apply (Balance.inyecta B h hb _ f (fun _ _ => Nat.mod_lt _ hb) hf).mp
  exact reconstruye B h _ hb (rangoPack B h f hb hf)

theorem corte (B n X V f : Nat) (hb : 0<B) (hx : X<B^(n+1))
    (hv : V<B^n) (eq : X=V+B^n*f) :
    V = pack B n (digito B X) ∧ f = digito B X n := by
  let x := digito B X
  have hc := reconstruye B (n+1) X hb hx
  have ha := Balance.anexa B n (x n) x
  have he := Balance.extPack B (n+1) (Balance.ultimo n x (x n)) x
    (by intro i _; by_cases hit : i=n <;> simp [Balance.ultimo,hit])
  rw [he,hc,eq] at ha
  have hp := Nat.pow_pos (n:=n) hb
  have small := rangoPack B n x hb (fun _ _ => Nat.mod_lt _ hb)
  have lower := congrArg (· % B^n) ha
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt small] at lower
  exact ⟨lower, Nat.mul_left_cancel hp (Nat.add_left_cancel (lower ▸ ha))⟩

theorem porPosicion (w h : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i<h → f i<2^w) (hg : ∀ i, i<h → g i<2^w) :
    pack (2^w) h f &&& pack (2^w) h g=0 ↔ ∀ i, i<h → f i &&& g i=0 := by
  induction h generalizing f g with
  | zero => simp [pack]
  | succ h ih =>
    rw [pack,pack,Bloques.separa _ _ _ _ _ (hf 0 (by omega)) (hg 0 (by omega)),
      ih _ _ (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]
    constructor
    · rintro ⟨h₀,hs⟩ i hi
      cases i with
      | zero => exact h₀
      | succ i => exact hs i (by omega)
    · intro hh; exact ⟨hh 0 (by omega), fun i hi => hh (i+1) (by omega)⟩

/-- En la base `B=2^(d+1)`, el peso alto de cada cifra es `2^d`. -/
theorem guardaAlta (d h X : Nat) (hx : X<(2^(d+1))^h) :
    X &&& (2^d * Bloques.geometrica (2^(d+1)) h) = 0 ↔
    ∀ i, i<h → digito (2^(d+1)) X i < 2^d := by
  let B := 2^(d+1)
  have hb : 0<B := Nat.two_pow_pos _
  have menor : 2^d < B := Nat.pow_lt_pow_right (by decide) (by omega)
  have left := reconstruye B h X hb hx
  have right : pack B h (fun _ => 2^d) = 2^d*Bloques.geometrica B h := by
    simpa [unidades] using (packEscalar B h (2^d) (fun _ => 1))
  have bloques := porPosicion (d+1) h (digito B X) (fun _ => 2^d)
    (fun _ _ => Nat.mod_lt _ hb) (fun _ _ => menor)
  change pack B h (digito B X) &&& pack B h (fun _ => 2^d) = 0 ↔ _ at bloques
  rw [left,right] at bloques
  rw [bloques]
  exact forall_congr' (fun i => imp_congr_right (fun _ => Guardas.bitAlto d _ (Nat.mod_lt _ hb)))

theorem guardaCero (w h X Z : Nat) (hx : X<(2^w)^h) (hz : Z<(2^w)^h)
    (hz01 : ∀ i, i<h → digito (2^w) Z i≤1) :
    X &&& ((2^w-1)*Z) = 0 ↔
    ∀ i, i<h → digito (2^w) Z i=1 → digito (2^w) X i=0 := by
  let B := 2^w
  have hb : 0<B := Nat.two_pow_pos _
  let z := digito B Z
  let x := digito B X
  have left := reconstruye B h X hb hx
  have right : pack B h (fun i => (B-1)*z i) = (B-1)*Z := by
    rw [packEscalar, reconstruye B h Z hb hz]
  have hr (i : Nat) (hi : i<h) : (B-1)*z i<B := by
    have h01 := hz01 i hi
    change z i≤1 at h01
    by_cases he : z i=0
    · simp [he,hb]
    · have o : z i=1 := by omega
      rw [o,Nat.mul_one]; omega
  have eqs := porPosicion w h x (fun i => (B-1)*z i) (fun _ _ => Nat.mod_lt _ hb) hr
  change pack B h (digito B X) &&& pack B h (fun i => (B-1)*z i)=0 ↔ _ at eqs
  rw [left,right] at eqs
  rw [eqs]
  apply forall_congr'; intro i; apply imp_congr_right; intro hi
  change x i &&& ((B-1)*z i)=0 ↔ (z i=1 → x i=0)
  have h01 := hz01 i hi
  change z i≤1 at h01
  by_cases he : z i=0
  · simp [he]
  · have o : z i=1 := by omega
    simpa [o,B] using (Guardas.cero w (x i) (Nat.mod_lt _ hb))

theorem cifraAnd (w X Y i : Nat) :
    digito (2^w) (X &&& Y) i = digito (2^w) X i &&& digito (2^w) Y i := by
  simp only [digito, ←Nat.pow_mul, ←Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem inclusion (w h M K : Nat) (hm : M<(2^w)^h) :
    M &&& K=M ↔ ∀ i, i<h →
    digito (2^w) M i &&& digito (2^w) K i = digito (2^w) M i := by
  constructor
  · intro he i _; rw [←cifraAnd,he]
  · intro he
    have hm' := Nat.lt_of_le_of_lt (show M &&& K ≤ M from Nat.and_le_left) hm
    have hp := Balance.extPack (2^w) h (digito (2^w) (M &&& K)) (digito (2^w) M)
      (fun i hi => (cifraAnd w M K i).trans (he i hi))
    simpa only [reconstruye _ _ _ (Nat.two_pow_pos w) hm',
      reconstruye _ _ _ (Nat.two_pow_pos w) hm] using hp

theorem franja (B n : Nat) :
    Bloques.geometrica B (n+1) = Bloques.geometrica B n + B^n := by
  have he := Balance.anexa B n 1 (fun _ => 1)
  have hf : Balance.ultimo n (fun _ => 1) 1 = fun _ => 1 := by
    funext i; simp [Balance.ultimo]
  simpa only [hf,unidades,Nat.mul_one] using he

/-- `n` transiciones ocupan `n+1` configuraciones, la última sin arista. -/
theorem arista (w n M : Nat) (hb : 1<2^w) (hm : M<(2^w)^(n+1)) :
    M &&& Bloques.geometrica (2^w) n = M ↔
    (∀ i, i<n → digito (2^w) M i ≤ 1) ∧ digito (2^w) M n = 0 := by
  let B := 2^w
  let k := Balance.ultimo n (fun _ => 1) 0
  have he : pack B (n+1) k = Bloques.geometrica B n := by
    simpa [k,unidades] using (Balance.anexa B n 0 (fun _ => 1))
  have bound : ∀ i, i<n+1 → k i < B := by
    intro i _; dsimp [k,Balance.ultimo]; split <;> omega
  have cifras i (hi : i<n+1) : digito B (Bloques.geometrica B n) i=k i := by
    rw [←he]; exact cifraPack B (n+1) k (by omega) bound i hi
  rw [inclusion w (n+1) M _ hm]
  change (∀ i, i<n+1 → digito B M i &&& digito B (Bloques.geometrica B n) i = digito B M i) ↔ _
  constructor
  · intro all
    constructor
    · intro i hi
      have hh := all i (by omega)
      rw [cifras i (by omega), show k i=1 from ite_eq_right (by omega)] at hh
      rw [←hh]; exact Nat.and_le_right
    · have hh := all n (by omega)
      rw [cifras n (by omega), show k n=0 from ite_eq_left rfl,Nat.and_zero] at hh
      exact hh.symm
  · rintro ⟨bits,last⟩ i hi
    rw [cifras i hi]
    by_cases heq : i=n
    · subst i; change digito B M n=0 at last; simp [k,Balance.ultimo,last]
    · have h01 := bits i (by omega)
      change digito B M i ≤ 1 at h01
      rw [show k i=1 from ite_eq_right heq]
      by_cases hz : digito B M i=0
      · simp [hz]
      · rw [show digito B M i=1 by omega]; decide

theorem aristaLiteral (w n M R T N : Nat) (hb : 1<2^w) (hm : M<N)
    (hN : N=(2^w)^(n+1)) (hR : R=Bloques.geometrica (2^w) (n+1))
    (hT : T=(2^w)^n) :
    M &&& (N-1-(R-T)) = 0 ↔
    (∀ i, i<n → digito (2^w) M i ≤ 1) ∧ digito (2^w) M n = 0 := by
  subst R T N
  rw [franja,Nat.add_sub_cancel]
  have geo : Bloques.geometrica (2^w) n < (2^w)^(n+1) := by
    have h := rangoPack (2^w) n (fun _ => 1) (Nat.two_pow_pos _) (fun _ _ => hb)
    rw [unidades] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
  have hcompl := Guardas.complemento (w*(n+1)) M (Bloques.geometrica (2^w) n)
    (by simpa [Nat.pow_mul] using hm) (by simpa [Nat.pow_mul] using geo)
  rw [Nat.pow_mul] at hcompl
  exact hcompl.trans (arista w n M hb hm)

def seleccion (B : Nat) (M : α → Nat) (e : α) (i : Nat) : Bool :=
  decide (digito B (M e) i=1)

theorem reempacaArista (B n X : Nat) (hb : 0<B) (hx : X<B^(n+1))
    (bits : ∀ i, i<n → digito B X i ≤ 1) (last : digito B X n=0) :
    X = pack B n (fun i => if digito B X i=1 then 1 else 0) := by
  let f := digito B X
  have eq := Balance.extPack B (n+1) (Balance.ultimo n f 0) f (by
    intro i _; by_cases hi : i=n <;> simp [Balance.ultimo,hi,f,last])
  have ext := Balance.anexa B n 0 f
  rw [eq,reconstruye _ _ _ hb hx] at ext
  simp only [Nat.mul_zero,Nat.add_zero] at ext
  refine ext.trans ?_
  apply Balance.extPack
  intro i hi
  have h01 := bits i hi
  dsimp [f]; split <;> omega

theorem seleccionUnica (w n : Nat) (es : List α) (M : α → Nat) (hb : 1<2^w)
    (bound : es.length < 2^w) (hm : ∀ e ∈ es, M e < (2^w)^(n+1))
    (mask : ∀ e ∈ es, M e &&& Bloques.geometrica (2^w) n = M e)
    (total : (es.map M).sum = Bloques.geometrica (2^w) n) :
    ∀ i, i<n → ∃ e, es.filter (fun j => seleccion (2^w) M j i)=[e] := by
  let B := 2^w
  have rep : es.map M = es.map (Balance.mascara B n (seleccion B M)) := by
    apply List.map_congr_left
    intro e mem
    have bits := (arista w n (M e) hb (hm e mem)).mp (mask e mem)
    simpa [Balance.mascara,seleccion] using
      reempacaArista B n (M e) (Nat.two_pow_pos w) (hm e mem) bits.1 bits.2
  apply (Balance.eligeUna B n es (seleccion B M) bound hb).mp
  rw [←rep,unidades,total]

/-- `Z` es la suma literal de las máscaras de una sublista elegida por `F`. -/
theorem guardaDeSublista (w n X : Nat) (es : List α) (M : α → Nat) (F : α → Bool)
    (hb : 1<2^w) (bound : es.length < 2^w) (hx : X<(2^w)^(n+1))
    (hm : ∀ e ∈ es, M e < (2^w)^(n+1))
    (mask : ∀ e ∈ es, M e &&& Bloques.geometrica (2^w) n = M e)
    (total : (es.map M).sum = Bloques.geometrica (2^w) n) :
    X &&& ((2^w-1)*((es.filter F).map M).sum) = 0 ↔
    ∀ i, i<n → (es.filter F).filter (fun e => seleccion (2^w) M e i) ≠ [] →
      digito (2^w) X i=0 := by
  let B := 2^w
  let sub := es.filter F
  let activas := fun i => sub.filter (fun e => seleccion B M e i)
  let z := fun i => (activas i).length
  let Z := (sub.map M).sum
  have repr : sub.map M = sub.map (Balance.mascara B n (seleccion B M)) := by
    apply List.map_congr_left
    intro e mem
    have he : e ∈ es := (List.mem_filter.mp mem).1
    have bits := (arista w n (M e) hb (hm e he)).mp (mask e he)
    simpa [Balance.mascara,seleccion] using
      reempacaArista B n (M e) (Nat.two_pow_pos w) (hm e he) bits.1 bits.2
  have empaqueta : Z = pack B n z := by
    change (sub.map M).sum = _
    rw [repr]; exact Balance.superpone B n sub (seleccion B M)
  have sizes (i : Nat) (hi : i<n) : z i≤1 := by
    obtain ⟨e,hit⟩ := seleccionUnica w n es M hb bound hm mask total i hi
    have orden : activas i = (es.filter (fun e => seleccion B M e i)).filter F := by
      simp [activas,sub,List.filter_filter,Bool.and_comm]
    change (activas i).length ≤ 1
    rw [orden,hit]; exact List.length_filter_le ..
  let f := Balance.ultimo n z 0
  have esZ : pack B (n+1) f = Z := by
    simpa only [Nat.mul_zero,Nat.add_zero,empaqueta] using Balance.anexa B n 0 z
  have bpos : 0<B := Nat.two_pow_pos w
  have bf (i : Nat) (hi : i<n+1) : f i≤1 := by
    by_cases hi' : i=n
    · simp [f,Balance.ultimo,hi']
    · simpa [f,Balance.ultimo,hi'] using sizes i (by omega)
  have small (i : Nat) (hi : i<n+1) : f i<B := Nat.lt_of_le_of_lt (bf i hi) hb
  have hz : Z<B^(n+1) := esZ ▸ rangoPack B (n+1) f bpos small
  have hzDig (i : Nat) (hi : i<n+1) : digito B Z i = f i := by
    rw [←esZ]; exact cifraPack B (n+1) f bpos small i hi
  have equivalencia := guardaCero w (n+1) X Z hx hz (fun i hi => hzDig i hi ▸ bf i hi)
  change X &&& ((B-1)*Z)=0 ↔ ∀ i, i<n → activas i≠[] → _
  rw [equivalencia]
  constructor
  · intro h i hi mem
    have nz : z i≠0 := by simpa [z] using mem
    have le := sizes i hi
    apply h i (by omega)
    change digito B Z i=1
    rw [hzDig i (by omega)]
    simp [f,Balance.ultimo,show i≠n by omega]; omega
  · intro h i hi bit
    change digito B Z i=1 at bit
    rw [hzDig i hi] at bit
    by_cases he : i=n
    · simp [f,Balance.ultimo,he] at bit
    · have yes : z i=1 := by simpa [f,Balance.ultimo,he] using bit
      exact h i (by omega) (by intro empty; simp [z,empty] at yes)

#print axioms reconstruye
#print axioms corte
#print axioms guardaAlta
#print axioms guardaCero
#print axioms aristaLiteral
#print axioms seleccionUnica
#print axioms guardaDeSublista

end H11.REGDigitos
