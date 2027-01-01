import Lectura96

/-!
MOSAICO-96, §7. Construcción de las medias cifras del transporte.
Los bits de entrada y los pares de salida están en orden de menor a mayor peso.
-/
namespace Mosaico96

def binaria : List Int → Prop
  | [] => True
  | f :: fs => (0 ≤ f ∧ f ≤ 1) ∧ (fs = [] → f = 0) ∧ binaria fs

def valorBits : List Int → Int
  | [] => 0
  | f :: fs => f + 2 * valorBits fs

def pesoCola : List Int → Int
  | [] => 0
  | f :: fs => 4 - 2*f + 2*pesoCola fs

def paresCola : List Int → List (Int × Int)
  | [] => []
  | f :: fs => (f, pesoCola fs) :: paresCola fs

theorem identidad (fs : List Int) :
    pesoCola fs + 2*valorBits fs + 4 = 4 * ↑(2^fs.length : Nat) := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
    rw [pesoCola, valorBits, List.length_cons, Nat.pow_succ]
    omega

theorem cotas {fs : List Int} (hb : binaria fs) :
    0 ≤ pesoCola fs ∧ 0 ≤ valorBits fs ∧
    (fs ≠ [] → 2*valorBits fs + 2 ≤ ↑(2^fs.length : Nat)) := by
  induction fs with
  | nil => simp [pesoCola,valorBits]
  | cons f fs ih =>
    rw [binaria] at hb
    obtain ⟨hf,ht,hb⟩ := hb
    obtain ⟨hp,hv,hs⟩ := ih hb
    rw [pesoCola,valorBits,List.length_cons,Nat.pow_succ]
    by_cases h : fs = []
    · have hh := ht h
      subst fs
      simp [hh,valorBits,pesoCola]
    have := hs h
    omega

theorem proyeccion (fs : List Int) :
    (paresCola fs).map Prod.fst = fs ∧ valor (paresCola fs) = valorBits fs := by
  induction fs with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih => simp [paresCola,ih.1,valor,valorBits,ih.2]

theorem restoCola (R : Int) (fs : List Int) :
    residuo R (paresCola fs) = pesoCola fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [paresCola,residuo,pesoCola,ih]
    omega

theorem sonAdmisibles {R : Int} {fs : List Int} (hb : binaria fs)
    (hR : 4 * ↑(2^fs.length : Nat) ≤ R) :
    admisibles R (paresCola fs) := by
  induction fs with
  | nil => trivial
  | cons f fs ih =>
    rw [binaria] at hb
    obtain ⟨hf,ht,hb⟩ := hb
    rw [List.length_cons,Nat.pow_succ] at hR
    have h := cotas hb
    have h' := identidad fs
    rw [paresCola,admisibles]
    refine ⟨hf, by omega, ?_, ih hb (by omega)⟩
    intro e
    have eq := (proyeccion fs).1
    rw [e,List.map_nil] at eq
    exact ⟨ht eq.symm,by rw [← eq]; rfl⟩

/-- La primera cifra se corrige en una unidad para recibir el único acarreo.
    La igualdad residual es exacta, con cociente cero. -/
theorem construccion {f : Int} {fs : List Int} {R d : Int}
    (hb : binaria (f :: fs)) (hw : fs ≠ [])
    (hr : R = ↑(2^((f :: fs).length+2) : Nat))
    (hd : d = 2*valorBits (f :: fs)+2) :
    ∃ c : Int, ∃ xs : List (Int × Int),
       0 < c ∧ ((f,c)::xs).map Prod.fst = f::fs ∧
       admisibles R ((f,c)::xs) ∧ valor ((f,c)::xs) = valorBits (f::fs) ∧
       d + residuo R ((f,c)::xs) = 0 ∧ 0 < d ∧ 2*d < R := by
  rw [binaria] at hb
  obtain ⟨hf,_,hb⟩ := hb
  have hi := identidad fs
  obtain ⟨hp,hv,hs⟩ := cotas hb
  have hh := hs hw
  rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.pow_succ] at hr
  rw [valorBits] at hd
  obtain ⟨e1,e2⟩ := proyeccion fs
  refine ⟨pesoCola fs + 1, paresCola fs, by omega, ?_, ?_, ?_, ?_, by omega, by omega⟩
  · rw [List.map_cons,e1]
  · rw [admisibles]
    refine ⟨hf, by omega, ?_, sonAdmisibles hb (by omega)⟩
    intro he
    rw [he,List.map_nil] at e1
    exact False.elim (hw e1.symm)
  · rw [valor,valorBits,e2]
  · rw [residuo, restoCola, Int.mul_add R (pesoCola fs) 1, Int.mul_one]
    omega

def transporte (R : Int) : List (Int × Int) → Int
  | [] => 0
  | (_,c)::xs => 2*c + R*transporte R xs

def prefijo (R : Int) : List (Int × Int) → Int
  | [] => 0
  | (f,_)::xs => 4 - 2*f + R*prefijo R xs

theorem identidad_residuo {R ρ : Int} (hρ : R = 2*ρ) (xs : List (Int × Int)) :
    residuo R xs = prefijo R xs - (ρ-1)*transporte R xs := by
  induction xs with
  | nil => simp [residuo,prefijo,transporte]
  | cons x xs ih =>
    obtain ⟨f,c⟩ := x
    rw [residuo,prefijo,transporte,ih]
    grind

theorem prefijo_exacto {R ρ d : Int} {xs : List (Int × Int)}
    (hρ : R = 2*ρ) (hc : d + residuo R xs = 0) :
    d + prefijo R xs = (ρ-1)*transporte R xs := by
  rw [identidad_residuo hρ] at hc
  omega

#print axioms prefijo_exacto
#print axioms construccion
end Mosaico96
