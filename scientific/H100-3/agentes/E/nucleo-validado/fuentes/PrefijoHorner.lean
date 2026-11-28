import Bloques

namespace H12.Prefijo

def hornerZ (base s : Int) (xs : List Int) := xs.foldl (fun a d => a*base+d) s
def geoZ (B : Int) : Nat → Int
  | 0 => 0
  | k+1 => geoZ B k * B+1

theorem geo_identidad (B : Int) (k : Nat) : (B-1)*geoZ B k=B^k-1 := by
  induction k with
  | zero => simp [geoZ]
  | succ k ih =>
    rw [geoZ,Int.mul_add,←Int.mul_assoc,ih,Int.pow_succ,Int.sub_mul,Int.one_mul,Int.mul_one]
    omega

theorem horner_repetido (B v : Int) (xs : List α) :
    hornerZ B 0 (xs.map (fun _ => v))=v*geoZ B xs.length := by
  have gen (ys : List α) : hornerZ B 0 (ys.reverse.map (fun _ => v))=v*geoZ B ys.length := by
    induction ys with
    | nil => simp [hornerZ,geoZ]
    | cons a ys ih =>
      unfold hornerZ at ih ⊢
      simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.foldl_append,
        List.foldl_cons,List.foldl_nil,ih,List.length_cons,geoZ,Int.mul_add,←Int.mul_assoc,Int.mul_one]
  simpa using gen xs.reverse

def Intervalo (B : Int) (z : Int) := 0≤z ∧ z<B
def Disj (x y : Int) := x.toNat &&& y.toNat = 0

theorem horner_disj (w : Nat) (xs : List (Int×Int)) (s t : Int)
    (hs : 0≤s) (ht : 0≤t)
    (cotas : ∀ z ∈ xs, Intervalo ((2^w:Nat):Int) z.1 ∧ Intervalo ((2^w:Nat):Int) z.2) :
    Disj (hornerZ ((2^w:Nat):Int) s (xs.map Prod.fst))
      (hornerZ ((2^w:Nat):Int) t (xs.map Prod.snd)) ↔
    Disj s t ∧ ∀ z ∈ xs, Disj z.1 z.2 := by
  let B : Int := ((2^w:Nat):Int)
  have hB : 0≤B := Int.natCast_nonneg _
  induction xs generalizing s t with
  | nil => simp [hornerZ]
  | cons z xs ih =>
    obtain ⟨x,y⟩ := z
    obtain ⟨⟨hx,ux⟩,⟨hy,uy⟩⟩ := cotas (x,y) (by simp)
    have sax : 0≤s*B := Int.mul_nonneg hs hB
    have tay : 0≤t*B := Int.mul_nonneg ht hB
    change Disj (hornerZ B (s*B+x) (xs.map Prod.fst)) (hornerZ B (t*B+y) (xs.map Prod.snd)) ↔ _
    apply Iff.trans (ih _ _ (Int.add_nonneg sax hx) (Int.add_nonneg tay hy)
      (fun v hv => cotas v (List.mem_cons_of_mem _ hv)))
    have sep : Disj (s*B+x) (t*B+y) ↔ Disj x y ∧ Disj s t := by
      unfold Disj
      rw [Int.toNat_add sax hx,Int.toNat_add tay hy,Int.toNat_mul hs hB,Int.toNat_mul ht hB]
      have xx : x.toNat < 2^w := (Int.toNat_lt hx).mpr ux
      have yy : y.toNat < 2^w := (Int.toNat_lt hy).mpr uy
      simpa only [B,Int.toNat_natCast,Nat.add_comm,Nat.mul_comm] using
        H11.Bloques.separa w x.toNat y.toNat s.toNat t.toNat xx yy
    rw [sep]
    simp only [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨hxy, hst⟩, hxs⟩; exact ⟨hst, hxy, hxs⟩
    · rintro ⟨hst, hxy, hxs⟩; exact ⟨⟨hxy, hst⟩, hxs⟩

theorem horner_domina (B s : Int) (xs : List Int) (base : 1≤B) (hs : 0≤s)
    (noNeg : ∀ z ∈ xs, 0≤z) :
    s≤hornerZ B s xs ∧ ∀ z ∈ xs, z≤hornerZ B s xs := by
  induction xs generalizing s with
  | nil => simp [hornerZ]
  | cons a xs ih =>
    have ha := noNeg a (by simp)
    have hmul := Int.mul_le_mul_of_nonneg_left base hs
    rw [Int.mul_one] at hmul
    have hstep : 0≤s*B+a := by omega
    obtain ⟨up,each⟩ := ih (s*B+a) hstep (fun z hz => noNeg z (List.mem_cons_of_mem a hz))
    change s≤hornerZ B (s*B+a) xs ∧ ∀ z ∈ a::xs, z≤hornerZ B (s*B+a) xs
    refine ⟨by omega,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · subst z; omega
    · exact each _ h

end H12.Prefijo
