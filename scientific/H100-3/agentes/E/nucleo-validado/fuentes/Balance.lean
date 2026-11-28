import Std

namespace H11.Balance

def pack (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + b * pack b n (fun i => f (i+1))

theorem extPack (b n : Nat) (f g : Nat → Nat) (h : ∀ i, i<n → f i=g i) :
    pack b n f=pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (by omega),ih _ _ (fun i hi => h (i+1) (by omega))]

theorem suma (b n : Nat) (f g : Nat → Nat) :
    pack b n (fun i => f i+g i)=pack b n f+pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1)),Nat.mul_add]
    omega

theorem inyecta (b n : Nat) (hb : 0<b) (f g : Nat → Nat)
    (hf : ∀ i, i<n → f i<b) (hg : ∀ i, i<n → g i<b) :
    pack b n f=pack b n g ↔ ∀ i, i<n → f i=g i := by
  refine ⟨?_,extPack b n f g⟩
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    intro eq
    change f 0+b*_=g 0+b*_ at eq
    have hd := congrArg (fun v => v%b) eq
    change (f 0+b*_)%b=(g 0+b*_)%b at hd
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (by omega)),
      Nat.mod_eq_of_lt (hg 0 (by omega))] at hd
    rw [hd] at eq
    have tail := Nat.mul_left_cancel hb (Nat.add_left_cancel eq)
    intro i hi
    cases i with
    | zero => exact hd
    | succ i =>
      exact ih (fun t => f (t+1)) (fun t => g (t+1))
        (fun k hk => hf (k+1) (by omega)) (fun k hk => hg (k+1) (by omega)) tail i (by omega)

theorem registro (H n I : Nat) (x inc dec : Nat → Nat)
    (pos : 0<H) (initial : I<2*H)
    (xlim : ∀ i, i<n+1 → x i<H)
    (flags : ∀ i, i<n → inc i≤1 ∧ dec i≤1) :
    pack (2*H) (n+1) x + (2*H)*pack (2*H) n dec =
      I + (2*H)*(pack (2*H) n x + pack (2*H) n inc) ↔
    x 0=I ∧ ∀ i, i<n → x (i+1)+dec i=x i+inc i := by
  let B := 2*H
  change x 0+B*pack B n (fun i => x (i+1)) + B*pack B n dec =
    I+B*(pack B n x+pack B n inc) ↔ _
  rw [Nat.add_assoc,←Nat.mul_add,←suma,←suma]
  have lhs : ∀ i, i<n → x (i+1)+dec i < B := by
    intro i hi
    have := xlim (i+1) (by omega)
    have := (flags i hi).2
    dsimp [B]; omega
  have rhs : ∀ i, i<n → x i+inc i < B := by
    intro i hi
    have := xlim i (by omega)
    have := (flags i hi).1
    dsimp [B]; omega
  have bp : 0<B := by dsimp [B]; omega
  have x0 : x 0 < B := by have := xlim 0 (by omega); dsimp [B]; omega
  have iff' := inyecta B n bp _ _ lhs rhs
  constructor
  · intro eq
    have hd := congrArg (fun v => v%B) eq
    change (x 0+B*_)%B=(I+B*_)%B at hd
    have ilim : I<B := initial
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x0,Nat.mod_eq_of_lt ilim] at hd
    rw [hd] at eq
    exact ⟨hd,iff'.1 (Nat.mul_left_cancel bp (Nat.add_left_cancel eq))⟩
  · rintro ⟨h,localEq⟩
    rw [h,iff'.2 localEq]

def ultimo (n : Nat) (f : Nat → Nat) (s i : Nat) := if i=n then s else f i

theorem anexa (b n s : Nat) (f : Nat → Nat) :
    pack b (n+1) (ultimo n f s)=pack b n f+b^n*s := by
  induction n generalizing f with
  | zero => simp [pack,ultimo]
  | succ n ih =>
    change f 0+b*pack b (n+1) (fun i => ultimo (n+1) f s (i+1)) =
      (f 0+b*pack b n (fun i => f (i+1)))+b^(n+1)*s
    have e : (fun i => ultimo (n+1) f s (i+1))=ultimo n (fun i => f (i+1)) s := by
      funext i
      simp [ultimo]
    rw [e,ih,Nat.mul_add,Nat.pow_succ]
    rw [Nat.add_assoc,Nat.mul_assoc,Nat.mul_left_comm b]

theorem control (b n ini fin : Nat) (src dst : Nat → Nat)
    (hb : 1<b) (hi : ini≤1) (hf : fin≤1)
    (bits : ∀ i, i<n → src i≤1 ∧ dst i≤1) :
    pack b n src + b^n*fin = ini+b*pack b n dst ↔
    ∀ i, i<n+1 → ultimo n src fin i = (match i with | 0 => ini | k+1 => dst k) := by
  let g : Nat → Nat := fun i => match i with | 0 => ini | k+1 => dst k
  change _ ↔ ∀ i, i<n+1 → ultimo n src fin i = g i
  have ext : pack b (n+1) g = ini+b*pack b n dst := rfl
  rw [←anexa,←ext]
  apply inyecta b (n+1) (by omega)
  · intro i h
    by_cases he : i=n
    · simp [ultimo,he]; omega
    · have := (bits i (by omega)).1
      simp [ultimo,he]; omega
  · intro i h
    cases i with
    | zero => dsimp [g]; omega
    | succ k => have := (bits k (by omega)).2; dsimp [g]; omega

def mascara (b n : Nat) (usa : α → Nat → Bool) (e : α) : Nat :=
  pack b n (fun i => if usa e i then 1 else 0)

theorem superpone (b n : Nat) (es : List α) (usa : α → Nat → Bool) :
    (es.map (mascara b n usa)).sum =
      pack b n (fun i => (es.filter (fun e => usa e i)).length) := by
  induction es with
  | nil =>
    simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil]
    induction n with
    | zero => rfl
    | succ n ih => simp [pack,←ih]
  | cons a es ih =>
    rw [List.map_cons,List.sum_cons,ih]
    unfold mascara
    rw [←suma]
    apply extPack
    intro i _
    cases h : usa a i <;> simp [h,Nat.add_comm]

theorem eligeUna (b n : Nat) (es : List α) (usa : α → Nat → Bool)
    (bound : es.length < b) (large : 1<b) :
    (es.map (mascara b n usa)).sum=pack b n (fun _ => 1) ↔
    ∀ i, i<n → ∃ e, es.filter (fun j => usa j i)=[e] := by
  rw [superpone]
  have small (i : Nat) (_ : i<n) : (es.filter (fun e => usa e i)).length<b :=
    Nat.lt_of_le_of_lt (List.length_filter_le ..) bound
  rw [inyecta b n (by omega) _ _ small (fun _ _ => large)]
  constructor
  · intro yes i hi
    have len := yes i hi
    cases filt : es.filter (fun j => usa j i) with
    | nil => simp [filt] at len
    | cons e tail =>
      have ht : tail=[] := by
        have := len
        simpa [filt] using this
      exact ⟨e,by rw [ht]⟩
  · intro yes i hi
    obtain ⟨e,eq⟩ := yes i hi
    simp [eq]

inductive Op where
  | salto
  | inc (r : Nat)
  | dec (r : Nat)
  | cero (r : Nat)

def aumentar : Op → Nat → Nat
  | .inc j, r => if r=j then 1 else 0
  | _, _ => 0

def disminuir : Op → Nat → Nat
  | .dec j, r => if r=j then 1 else 0
  | _, _ => 0

def guarda (op : Op) (x : Nat → Nat) : Prop :=
  match op with
  | .cero r => x r=0
  | _ => True

def paso (op : Op) (x y : Nat → Nat) : Prop :=
  match op with
  | .salto => y=x
  | .cero j => x j=0 ∧ y=x
  | .inc j => y=(fun r => if r=j then x r+1 else x r)
  | .dec j => 0<x j ∧ y=(fun r => if r=j then x r-1 else x r)

theorem semanticaDeArista (op : Op) (x y : Nat → Nat) :
    (guarda op x ∧ ∀ r, y r + disminuir op r = x r + aumentar op r) ↔ paso op x y := by
  cases op with
  | salto =>
    simp only [guarda,disminuir,aumentar,paso,Nat.add_zero,true_and]
    exact ⟨fun h => funext h, fun h r => congrFun h r⟩
  | cero j =>
    simp only [guarda,disminuir,aumentar,paso,Nat.add_zero]
    exact ⟨fun ⟨g,h⟩ => ⟨g,funext h⟩,fun ⟨g,h⟩ => ⟨g,fun r => congrFun h r⟩⟩
  | inc j =>
    simp only [guarda,disminuir,aumentar,paso,Nat.add_zero,true_and]
    constructor
    · intro h; funext r; specialize h r; split <;> rename_i hr <;> simp_all
    · intro h r; rw [h]; by_cases hr : r=j <;> simp [hr]
  | dec j =>
    simp only [guarda,disminuir,aumentar,paso,Nat.add_zero,true_and]
    constructor
    · intro h
      have hj := h j
      simp at hj
      refine ⟨by omega, ?_⟩
      funext r
      specialize h r
      split <;> rename_i hr <;> simp [hr] at h ⊢ <;> omega
    · rintro ⟨g,h⟩ r
      rw [h]
      by_cases hr : r=j <;> simp [hr] <;> omega

#print axioms eligeUna
#print axioms semanticaDeArista
#print axioms registro
#print axioms control
end H11.Balance
