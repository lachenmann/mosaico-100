import AMLiteral
import AMVerificadorV1
import Lean
open Lean Elab Term
namespace RevisorClaude
open H100AM H100.Circuito

elab "v1const%" : term => do
  let v1 ← IO.ofExcept (Json.parse (← IO.FS.readFile "H100-3/agentes/E/MOSAICO-100-AM-v1.json"))
  let cs ← IO.ofExcept ((← IO.ofExcept (v1.getObjVal? "constantes")).getArr?)
  unless cs.size==12 do throwError "constantes v1"
  let n := Lean.mkConst ``Nat
  return cs.foldr (fun x acc => mkApp3 (Lean.mkConst ``List.cons [.zero]) n (mkNatLit (x.getNat?.toOption.get!)) acc) (mkApp (Lean.mkConst ``List.nil [.zero]) n)

def constV1 : List Nat := v1const%
theorem constV1_eq : constV1 = constantesAM := by rfl

def sigma (e p : Nat) (w : Fin 145 → H21.Enunciado.Positivo) (i : Nat) : Int :=
  if i = 0 then e else if i = 1 then p
  else if h : i < 147 then ((w ⟨i-2, by omega⟩).val : Int)
  else ((constV1.getD (i-147) 0 : Nat) : Int)


variable (e p : Nat) (w : Fin 145 → H21.Enunciado.Positivo)

theorem ag0 : sigma e p w (H100AMV1E.referencia 0) = valorAM e p w 0 := by
  have h : ev e p (primeras w) 0 = (e:Int) := (valor_ec _ _ 0 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h]

theorem ag1 : sigma e p w (H100AMV1E.referencia 1) = valorAM e p w 1 := by
  have h : ev e p (primeras w) 1 = (p:Int) := (valor_ec _ _ 1 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h]

theorem ag2 : sigma e p w (H100AMV1E.referencia 2) = valorAM e p w 2 := by
  have h : ev e p (primeras w) 2 = ((primeras w ⟨0, by omega⟩).val:Int) := (valor_ec _ _ 2 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag3 : sigma e p w (H100AMV1E.referencia 3) = valorAM e p w 3 := by
  have h : ev e p (primeras w) 3 = ((primeras w ⟨1, by omega⟩).val:Int) := (valor_ec _ _ 3 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag4 : sigma e p w (H100AMV1E.referencia 4) = valorAM e p w 4 := by
  have h : ev e p (primeras w) 4 = ((primeras w ⟨2, by omega⟩).val:Int) := (valor_ec _ _ 4 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag5 : sigma e p w (H100AMV1E.referencia 5) = valorAM e p w 5 := by
  have h : ev e p (primeras w) 5 = ((primeras w ⟨3, by omega⟩).val:Int) := (valor_ec _ _ 5 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag6 : sigma e p w (H100AMV1E.referencia 6) = valorAM e p w 6 := by
  have h : ev e p (primeras w) 6 = ((primeras w ⟨4, by omega⟩).val:Int) := (valor_ec _ _ 6 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag7 : sigma e p w (H100AMV1E.referencia 7) = valorAM e p w 7 := by
  have h : ev e p (primeras w) 7 = ((primeras w ⟨5, by omega⟩).val:Int) := (valor_ec _ _ 7 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag8 : sigma e p w (H100AMV1E.referencia 8) = valorAM e p w 8 := by
  have h : ev e p (primeras w) 8 = ((primeras w ⟨6, by omega⟩).val:Int) := (valor_ec _ _ 8 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag9 : sigma e p w (H100AMV1E.referencia 9) = valorAM e p w 9 := by
  have h : ev e p (primeras w) 9 = ((primeras w ⟨7, by omega⟩).val:Int) := (valor_ec _ _ 9 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag10 : sigma e p w (H100AMV1E.referencia 10) = valorAM e p w 10 := by
  have h : ev e p (primeras w) 10 = ((primeras w ⟨8, by omega⟩).val:Int) := (valor_ec _ _ 10 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag11 : sigma e p w (H100AMV1E.referencia 11) = valorAM e p w 11 := by
  have h : ev e p (primeras w) 11 = ((primeras w ⟨9, by omega⟩).val:Int) := (valor_ec _ _ 11 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag12 : sigma e p w (H100AMV1E.referencia 12) = valorAM e p w 12 := by
  have h : ev e p (primeras w) 12 = ((primeras w ⟨10, by omega⟩).val:Int) := (valor_ec _ _ 12 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag13 : sigma e p w (H100AMV1E.referencia 13) = valorAM e p w 13 := by
  have h : ev e p (primeras w) 13 = ((primeras w ⟨11, by omega⟩).val:Int) := (valor_ec _ _ 13 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag14 : sigma e p w (H100AMV1E.referencia 14) = valorAM e p w 14 := by
  have h : ev e p (primeras w) 14 = ((primeras w ⟨12, by omega⟩).val:Int) := (valor_ec _ _ 14 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag15 : sigma e p w (H100AMV1E.referencia 15) = valorAM e p w 15 := by
  have h : ev e p (primeras w) 15 = ((primeras w ⟨13, by omega⟩).val:Int) := (valor_ec _ _ 15 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag16 : sigma e p w (H100AMV1E.referencia 16) = valorAM e p w 16 := by
  have h : ev e p (primeras w) 16 = ((primeras w ⟨14, by omega⟩).val:Int) := (valor_ec _ _ 16 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag17 : sigma e p w (H100AMV1E.referencia 17) = valorAM e p w 17 := by
  have h : ev e p (primeras w) 17 = ((primeras w ⟨15, by omega⟩).val:Int) := (valor_ec _ _ 17 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag18 : sigma e p w (H100AMV1E.referencia 18) = valorAM e p w 18 := by
  have h : ev e p (primeras w) 18 = ((primeras w ⟨16, by omega⟩).val:Int) := (valor_ec _ _ 18 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag19 : sigma e p w (H100AMV1E.referencia 19) = valorAM e p w 19 := by
  have h : ev e p (primeras w) 19 = ((primeras w ⟨17, by omega⟩).val:Int) := (valor_ec _ _ 19 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag20 : sigma e p w (H100AMV1E.referencia 20) = valorAM e p w 20 := by
  have h : ev e p (primeras w) 20 = ((primeras w ⟨18, by omega⟩).val:Int) := (valor_ec _ _ 20 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag21 : sigma e p w (H100AMV1E.referencia 21) = valorAM e p w 21 := by
  have h : ev e p (primeras w) 21 = ((primeras w ⟨19, by omega⟩).val:Int) := (valor_ec _ _ 21 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag22 : sigma e p w (H100AMV1E.referencia 22) = valorAM e p w 22 := by
  have h : ev e p (primeras w) 22 = ((primeras w ⟨20, by omega⟩).val:Int) := (valor_ec _ _ 22 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag23 : sigma e p w (H100AMV1E.referencia 23) = valorAM e p w 23 := by
  have h : ev e p (primeras w) 23 = ((primeras w ⟨21, by omega⟩).val:Int) := (valor_ec _ _ 23 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag24 : sigma e p w (H100AMV1E.referencia 24) = valorAM e p w 24 := by
  have h : ev e p (primeras w) 24 = ((primeras w ⟨22, by omega⟩).val:Int) := (valor_ec _ _ 24 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag25 : sigma e p w (H100AMV1E.referencia 25) = valorAM e p w 25 := by
  have h : ev e p (primeras w) 25 = ((primeras w ⟨23, by omega⟩).val:Int) := (valor_ec _ _ 25 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag26 : sigma e p w (H100AMV1E.referencia 26) = valorAM e p w 26 := by
  have h : ev e p (primeras w) 26 = ((primeras w ⟨24, by omega⟩).val:Int) := (valor_ec _ _ 26 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag27 : sigma e p w (H100AMV1E.referencia 27) = valorAM e p w 27 := by
  have h : ev e p (primeras w) 27 = ((primeras w ⟨25, by omega⟩).val:Int) := (valor_ec _ _ 27 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag28 : sigma e p w (H100AMV1E.referencia 28) = valorAM e p w 28 := by
  have h : ev e p (primeras w) 28 = ((primeras w ⟨26, by omega⟩).val:Int) := (valor_ec _ _ 28 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag29 : sigma e p w (H100AMV1E.referencia 29) = valorAM e p w 29 := by
  have h : ev e p (primeras w) 29 = ((primeras w ⟨27, by omega⟩).val:Int) := (valor_ec _ _ 29 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag30 : sigma e p w (H100AMV1E.referencia 30) = valorAM e p w 30 := by
  have h : ev e p (primeras w) 30 = ((primeras w ⟨28, by omega⟩).val:Int) := (valor_ec _ _ 30 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag31 : sigma e p w (H100AMV1E.referencia 31) = valorAM e p w 31 := by
  have h : ev e p (primeras w) 31 = ((primeras w ⟨29, by omega⟩).val:Int) := (valor_ec _ _ 31 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag32 : sigma e p w (H100AMV1E.referencia 32) = valorAM e p w 32 := by
  have h : ev e p (primeras w) 32 = ((primeras w ⟨30, by omega⟩).val:Int) := (valor_ec _ _ 32 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag33 : sigma e p w (H100AMV1E.referencia 33) = valorAM e p w 33 := by
  have h : ev e p (primeras w) 33 = ((primeras w ⟨31, by omega⟩).val:Int) := (valor_ec _ _ 33 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag34 : sigma e p w (H100AMV1E.referencia 34) = valorAM e p w 34 := by
  have h : ev e p (primeras w) 34 = ((primeras w ⟨32, by omega⟩).val:Int) := (valor_ec _ _ 34 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag35 : sigma e p w (H100AMV1E.referencia 35) = valorAM e p w 35 := by
  have h : ev e p (primeras w) 35 = ((primeras w ⟨33, by omega⟩).val:Int) := (valor_ec _ _ 35 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag36 : sigma e p w (H100AMV1E.referencia 36) = valorAM e p w 36 := by
  have h : ev e p (primeras w) 36 = ((primeras w ⟨34, by omega⟩).val:Int) := (valor_ec _ _ 36 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag37 : sigma e p w (H100AMV1E.referencia 37) = valorAM e p w 37 := by
  have h : ev e p (primeras w) 37 = ((primeras w ⟨35, by omega⟩).val:Int) := (valor_ec _ _ 37 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag38 : sigma e p w (H100AMV1E.referencia 38) = valorAM e p w 38 := by
  have h : ev e p (primeras w) 38 = ((primeras w ⟨36, by omega⟩).val:Int) := (valor_ec _ _ 38 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag39 : sigma e p w (H100AMV1E.referencia 39) = valorAM e p w 39 := by
  have h : ev e p (primeras w) 39 = ((primeras w ⟨37, by omega⟩).val:Int) := (valor_ec _ _ 39 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag40 : sigma e p w (H100AMV1E.referencia 40) = valorAM e p w 40 := by
  have h : ev e p (primeras w) 40 = ((primeras w ⟨38, by omega⟩).val:Int) := (valor_ec _ _ 40 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag41 : sigma e p w (H100AMV1E.referencia 41) = valorAM e p w 41 := by
  have h : ev e p (primeras w) 41 = ((primeras w ⟨39, by omega⟩).val:Int) := (valor_ec _ _ 41 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag42 : sigma e p w (H100AMV1E.referencia 42) = valorAM e p w 42 := by
  have h : ev e p (primeras w) 42 = ((primeras w ⟨40, by omega⟩).val:Int) := (valor_ec _ _ 42 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag43 : sigma e p w (H100AMV1E.referencia 43) = valorAM e p w 43 := by
  have h : ev e p (primeras w) 43 = ((primeras w ⟨41, by omega⟩).val:Int) := (valor_ec _ _ 43 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag44 : sigma e p w (H100AMV1E.referencia 44) = valorAM e p w 44 := by
  have h : ev e p (primeras w) 44 = ((primeras w ⟨42, by omega⟩).val:Int) := (valor_ec _ _ 44 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag45 : sigma e p w (H100AMV1E.referencia 45) = valorAM e p w 45 := by
  have h : ev e p (primeras w) 45 = ((primeras w ⟨43, by omega⟩).val:Int) := (valor_ec _ _ 45 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag46 : sigma e p w (H100AMV1E.referencia 46) = valorAM e p w 46 := by
  have h : ev e p (primeras w) 46 = ((primeras w ⟨44, by omega⟩).val:Int) := (valor_ec _ _ 46 (by rfl)).trans rfl
  simp [sigma, valorAM, H100AMV1E.referencia, h, primeras]

theorem ag47 : sigma e p w (H100AMV1E.referencia 47) = valorAM e p w 47 := by
  have h : ev e p (primeras w) 47 = ((constanteDag 47 : Nat):Int) := (valor_ec _ _ 47 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag48 : sigma e p w (H100AMV1E.referencia 48) = valorAM e p w 48 := by
  have h : ev e p (primeras w) 48 = ((constanteDag 48 : Nat):Int) := (valor_ec _ _ 48 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag49 : sigma e p w (H100AMV1E.referencia 49) = valorAM e p w 49 := by
  have h : ev e p (primeras w) 49 = ((constanteDag 49 : Nat):Int) := (valor_ec _ _ 49 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag50 : sigma e p w (H100AMV1E.referencia 50) = valorAM e p w 50 := by
  have h : ev e p (primeras w) 50 = ((constanteDag 50 : Nat):Int) := (valor_ec _ _ 50 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag51 : sigma e p w (H100AMV1E.referencia 51) = valorAM e p w 51 := by
  have h : ev e p (primeras w) 51 = ((constanteDag 51 : Nat):Int) := (valor_ec _ _ 51 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag52 : sigma e p w (H100AMV1E.referencia 52) = valorAM e p w 52 := by
  have h : ev e p (primeras w) 52 = ((constanteDag 52 : Nat):Int) := (valor_ec _ _ 52 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag53 : sigma e p w (H100AMV1E.referencia 53) = valorAM e p w 53 := by
  have h : ev e p (primeras w) 53 = ((constanteDag 53 : Nat):Int) := (valor_ec _ _ 53 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag54 : sigma e p w (H100AMV1E.referencia 54) = valorAM e p w 54 := by
  have h : ev e p (primeras w) 54 = ((constanteDag 54 : Nat):Int) := (valor_ec _ _ 54 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag55 : sigma e p w (H100AMV1E.referencia 55) = valorAM e p w 55 := by
  have h : ev e p (primeras w) 55 = ((constanteDag 55 : Nat):Int) := (valor_ec _ _ 55 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag56 : sigma e p w (H100AMV1E.referencia 56) = valorAM e p w 56 := by
  have h : ev e p (primeras w) 56 = ((constanteDag 56 : Nat):Int) := (valor_ec _ _ 56 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag57 : sigma e p w (H100AMV1E.referencia 57) = valorAM e p w 57 := by
  have h : ev e p (primeras w) 57 = ((constanteDag 57 : Nat):Int) := (valor_ec _ _ 57 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag58 : sigma e p w (H100AMV1E.referencia 58) = valorAM e p w 58 := by
  have h : ev e p (primeras w) 58 = ((constanteDag 58 : Nat):Int) := (valor_ec _ _ 58 (by rfl)).trans rfl
  simp only [sigma, valorAM, H100AMV1E.referencia, h]
  rfl

theorem ag59 : sigma e p w (H100AMV1E.referencia 59) = valorAM e p w 59 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag60 : sigma e p w (H100AMV1E.referencia 60) = valorAM e p w 60 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag61 : sigma e p w (H100AMV1E.referencia 61) = valorAM e p w 61 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag62 : sigma e p w (H100AMV1E.referencia 62) = valorAM e p w 62 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag63 : sigma e p w (H100AMV1E.referencia 63) = valorAM e p w 63 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag64 : sigma e p w (H100AMV1E.referencia 64) = valorAM e p w 64 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag65 : sigma e p w (H100AMV1E.referencia 65) = valorAM e p w 65 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag66 : sigma e p w (H100AMV1E.referencia 66) = valorAM e p w 66 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag67 : sigma e p w (H100AMV1E.referencia 67) = valorAM e p w 67 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag68 : sigma e p w (H100AMV1E.referencia 68) = valorAM e p w 68 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag69 : sigma e p w (H100AMV1E.referencia 69) = valorAM e p w 69 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag70 : sigma e p w (H100AMV1E.referencia 70) = valorAM e p w 70 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag71 : sigma e p w (H100AMV1E.referencia 71) = valorAM e p w 71 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag72 : sigma e p w (H100AMV1E.referencia 72) = valorAM e p w 72 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag73 : sigma e p w (H100AMV1E.referencia 73) = valorAM e p w 73 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag74 : sigma e p w (H100AMV1E.referencia 74) = valorAM e p w 74 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag75 : sigma e p w (H100AMV1E.referencia 75) = valorAM e p w 75 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag76 : sigma e p w (H100AMV1E.referencia 76) = valorAM e p w 76 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag77 : sigma e p w (H100AMV1E.referencia 77) = valorAM e p w 77 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag78 : sigma e p w (H100AMV1E.referencia 78) = valorAM e p w 78 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag79 : sigma e p w (H100AMV1E.referencia 79) = valorAM e p w 79 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag80 : sigma e p w (H100AMV1E.referencia 80) = valorAM e p w 80 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag81 : sigma e p w (H100AMV1E.referencia 81) = valorAM e p w 81 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag82 : sigma e p w (H100AMV1E.referencia 82) = valorAM e p w 82 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag83 : sigma e p w (H100AMV1E.referencia 83) = valorAM e p w 83 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag84 : sigma e p w (H100AMV1E.referencia 84) = valorAM e p w 84 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag85 : sigma e p w (H100AMV1E.referencia 85) = valorAM e p w 85 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag86 : sigma e p w (H100AMV1E.referencia 86) = valorAM e p w 86 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag87 : sigma e p w (H100AMV1E.referencia 87) = valorAM e p w 87 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag88 : sigma e p w (H100AMV1E.referencia 88) = valorAM e p w 88 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag89 : sigma e p w (H100AMV1E.referencia 89) = valorAM e p w 89 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag90 : sigma e p w (H100AMV1E.referencia 90) = valorAM e p w 90 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag91 : sigma e p w (H100AMV1E.referencia 91) = valorAM e p w 91 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag92 : sigma e p w (H100AMV1E.referencia 92) = valorAM e p w 92 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag93 : sigma e p w (H100AMV1E.referencia 93) = valorAM e p w 93 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag94 : sigma e p w (H100AMV1E.referencia 94) = valorAM e p w 94 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag95 : sigma e p w (H100AMV1E.referencia 95) = valorAM e p w 95 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag96 : sigma e p w (H100AMV1E.referencia 96) = valorAM e p w 96 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag97 : sigma e p w (H100AMV1E.referencia 97) = valorAM e p w 97 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag98 : sigma e p w (H100AMV1E.referencia 98) = valorAM e p w 98 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag99 : sigma e p w (H100AMV1E.referencia 99) = valorAM e p w 99 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag100 : sigma e p w (H100AMV1E.referencia 100) = valorAM e p w 100 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag101 : sigma e p w (H100AMV1E.referencia 101) = valorAM e p w 101 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag102 : sigma e p w (H100AMV1E.referencia 102) = valorAM e p w 102 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag103 : sigma e p w (H100AMV1E.referencia 103) = valorAM e p w 103 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag104 : sigma e p w (H100AMV1E.referencia 104) = valorAM e p w 104 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag105 : sigma e p w (H100AMV1E.referencia 105) = valorAM e p w 105 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag106 : sigma e p w (H100AMV1E.referencia 106) = valorAM e p w 106 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag107 : sigma e p w (H100AMV1E.referencia 107) = valorAM e p w 107 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag108 : sigma e p w (H100AMV1E.referencia 108) = valorAM e p w 108 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag109 : sigma e p w (H100AMV1E.referencia 109) = valorAM e p w 109 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag110 : sigma e p w (H100AMV1E.referencia 110) = valorAM e p w 110 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag111 : sigma e p w (H100AMV1E.referencia 111) = valorAM e p w 111 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag112 : sigma e p w (H100AMV1E.referencia 112) = valorAM e p w 112 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag113 : sigma e p w (H100AMV1E.referencia 113) = valorAM e p w 113 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag114 : sigma e p w (H100AMV1E.referencia 114) = valorAM e p w 114 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag115 : sigma e p w (H100AMV1E.referencia 115) = valorAM e p w 115 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag116 : sigma e p w (H100AMV1E.referencia 116) = valorAM e p w 116 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag117 : sigma e p w (H100AMV1E.referencia 117) = valorAM e p w 117 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag118 : sigma e p w (H100AMV1E.referencia 118) = valorAM e p w 118 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag119 : sigma e p w (H100AMV1E.referencia 119) = valorAM e p w 119 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag120 : sigma e p w (H100AMV1E.referencia 120) = valorAM e p w 120 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag121 : sigma e p w (H100AMV1E.referencia 121) = valorAM e p w 121 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag122 : sigma e p w (H100AMV1E.referencia 122) = valorAM e p w 122 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag123 : sigma e p w (H100AMV1E.referencia 123) = valorAM e p w 123 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag124 : sigma e p w (H100AMV1E.referencia 124) = valorAM e p w 124 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag125 : sigma e p w (H100AMV1E.referencia 125) = valorAM e p w 125 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag126 : sigma e p w (H100AMV1E.referencia 126) = valorAM e p w 126 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag127 : sigma e p w (H100AMV1E.referencia 127) = valorAM e p w 127 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag128 : sigma e p w (H100AMV1E.referencia 128) = valorAM e p w 128 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag129 : sigma e p w (H100AMV1E.referencia 129) = valorAM e p w 129 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag130 : sigma e p w (H100AMV1E.referencia 130) = valorAM e p w 130 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag131 : sigma e p w (H100AMV1E.referencia 131) = valorAM e p w 131 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag132 : sigma e p w (H100AMV1E.referencia 132) = valorAM e p w 132 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag133 : sigma e p w (H100AMV1E.referencia 133) = valorAM e p w 133 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag134 : sigma e p w (H100AMV1E.referencia 134) = valorAM e p w 134 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag135 : sigma e p w (H100AMV1E.referencia 135) = valorAM e p w 135 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag136 : sigma e p w (H100AMV1E.referencia 136) = valorAM e p w 136 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag137 : sigma e p w (H100AMV1E.referencia 137) = valorAM e p w 137 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag138 : sigma e p w (H100AMV1E.referencia 138) = valorAM e p w 138 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag139 : sigma e p w (H100AMV1E.referencia 139) = valorAM e p w 139 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag140 : sigma e p w (H100AMV1E.referencia 140) = valorAM e p w 140 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag141 : sigma e p w (H100AMV1E.referencia 141) = valorAM e p w 141 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag142 : sigma e p w (H100AMV1E.referencia 142) = valorAM e p w 142 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag143 : sigma e p w (H100AMV1E.referencia 143) = valorAM e p w 143 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag144 : sigma e p w (H100AMV1E.referencia 144) = valorAM e p w 144 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag145 : sigma e p w (H100AMV1E.referencia 145) = valorAM e p w 145 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag146 : sigma e p w (H100AMV1E.referencia 146) = valorAM e p w 146 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag147 : sigma e p w (H100AMV1E.referencia 147) = valorAM e p w 147 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag148 : sigma e p w (H100AMV1E.referencia 148) = valorAM e p w 148 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag149 : sigma e p w (H100AMV1E.referencia 149) = valorAM e p w 149 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag150 : sigma e p w (H100AMV1E.referencia 150) = valorAM e p w 150 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag151 : sigma e p w (H100AMV1E.referencia 151) = valorAM e p w 151 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag152 : sigma e p w (H100AMV1E.referencia 152) = valorAM e p w 152 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag153 : sigma e p w (H100AMV1E.referencia 153) = valorAM e p w 153 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag154 : sigma e p w (H100AMV1E.referencia 154) = valorAM e p w 154 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag155 : sigma e p w (H100AMV1E.referencia 155) = valorAM e p w 155 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag156 : sigma e p w (H100AMV1E.referencia 156) = valorAM e p w 156 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag157 : sigma e p w (H100AMV1E.referencia 157) = valorAM e p w 157 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem ag158 : sigma e p w (H100AMV1E.referencia 158) = valorAM e p w 158 := by
  simp [sigma, valorAM, H100AMV1E.referencia]

theorem acuerdo : ∀ i, i < 159 → sigma e p w (H100AMV1E.referencia i) = valorAM e p w i
  | 0, _ => ag0 e p w
  | 1, _ => ag1 e p w
  | 2, _ => ag2 e p w
  | 3, _ => ag3 e p w
  | 4, _ => ag4 e p w
  | 5, _ => ag5 e p w
  | 6, _ => ag6 e p w
  | 7, _ => ag7 e p w
  | 8, _ => ag8 e p w
  | 9, _ => ag9 e p w
  | 10, _ => ag10 e p w
  | 11, _ => ag11 e p w
  | 12, _ => ag12 e p w
  | 13, _ => ag13 e p w
  | 14, _ => ag14 e p w
  | 15, _ => ag15 e p w
  | 16, _ => ag16 e p w
  | 17, _ => ag17 e p w
  | 18, _ => ag18 e p w
  | 19, _ => ag19 e p w
  | 20, _ => ag20 e p w
  | 21, _ => ag21 e p w
  | 22, _ => ag22 e p w
  | 23, _ => ag23 e p w
  | 24, _ => ag24 e p w
  | 25, _ => ag25 e p w
  | 26, _ => ag26 e p w
  | 27, _ => ag27 e p w
  | 28, _ => ag28 e p w
  | 29, _ => ag29 e p w
  | 30, _ => ag30 e p w
  | 31, _ => ag31 e p w
  | 32, _ => ag32 e p w
  | 33, _ => ag33 e p w
  | 34, _ => ag34 e p w
  | 35, _ => ag35 e p w
  | 36, _ => ag36 e p w
  | 37, _ => ag37 e p w
  | 38, _ => ag38 e p w
  | 39, _ => ag39 e p w
  | 40, _ => ag40 e p w
  | 41, _ => ag41 e p w
  | 42, _ => ag42 e p w
  | 43, _ => ag43 e p w
  | 44, _ => ag44 e p w
  | 45, _ => ag45 e p w
  | 46, _ => ag46 e p w
  | 47, _ => ag47 e p w
  | 48, _ => ag48 e p w
  | 49, _ => ag49 e p w
  | 50, _ => ag50 e p w
  | 51, _ => ag51 e p w
  | 52, _ => ag52 e p w
  | 53, _ => ag53 e p w
  | 54, _ => ag54 e p w
  | 55, _ => ag55 e p w
  | 56, _ => ag56 e p w
  | 57, _ => ag57 e p w
  | 58, _ => ag58 e p w
  | 59, _ => ag59 e p w
  | 60, _ => ag60 e p w
  | 61, _ => ag61 e p w
  | 62, _ => ag62 e p w
  | 63, _ => ag63 e p w
  | 64, _ => ag64 e p w
  | 65, _ => ag65 e p w
  | 66, _ => ag66 e p w
  | 67, _ => ag67 e p w
  | 68, _ => ag68 e p w
  | 69, _ => ag69 e p w
  | 70, _ => ag70 e p w
  | 71, _ => ag71 e p w
  | 72, _ => ag72 e p w
  | 73, _ => ag73 e p w
  | 74, _ => ag74 e p w
  | 75, _ => ag75 e p w
  | 76, _ => ag76 e p w
  | 77, _ => ag77 e p w
  | 78, _ => ag78 e p w
  | 79, _ => ag79 e p w
  | 80, _ => ag80 e p w
  | 81, _ => ag81 e p w
  | 82, _ => ag82 e p w
  | 83, _ => ag83 e p w
  | 84, _ => ag84 e p w
  | 85, _ => ag85 e p w
  | 86, _ => ag86 e p w
  | 87, _ => ag87 e p w
  | 88, _ => ag88 e p w
  | 89, _ => ag89 e p w
  | 90, _ => ag90 e p w
  | 91, _ => ag91 e p w
  | 92, _ => ag92 e p w
  | 93, _ => ag93 e p w
  | 94, _ => ag94 e p w
  | 95, _ => ag95 e p w
  | 96, _ => ag96 e p w
  | 97, _ => ag97 e p w
  | 98, _ => ag98 e p w
  | 99, _ => ag99 e p w
  | 100, _ => ag100 e p w
  | 101, _ => ag101 e p w
  | 102, _ => ag102 e p w
  | 103, _ => ag103 e p w
  | 104, _ => ag104 e p w
  | 105, _ => ag105 e p w
  | 106, _ => ag106 e p w
  | 107, _ => ag107 e p w
  | 108, _ => ag108 e p w
  | 109, _ => ag109 e p w
  | 110, _ => ag110 e p w
  | 111, _ => ag111 e p w
  | 112, _ => ag112 e p w
  | 113, _ => ag113 e p w
  | 114, _ => ag114 e p w
  | 115, _ => ag115 e p w
  | 116, _ => ag116 e p w
  | 117, _ => ag117 e p w
  | 118, _ => ag118 e p w
  | 119, _ => ag119 e p w
  | 120, _ => ag120 e p w
  | 121, _ => ag121 e p w
  | 122, _ => ag122 e p w
  | 123, _ => ag123 e p w
  | 124, _ => ag124 e p w
  | 125, _ => ag125 e p w
  | 126, _ => ag126 e p w
  | 127, _ => ag127 e p w
  | 128, _ => ag128 e p w
  | 129, _ => ag129 e p w
  | 130, _ => ag130 e p w
  | 131, _ => ag131 e p w
  | 132, _ => ag132 e p w
  | 133, _ => ag133 e p w
  | 134, _ => ag134 e p w
  | 135, _ => ag135 e p w
  | 136, _ => ag136 e p w
  | 137, _ => ag137 e p w
  | 138, _ => ag138 e p w
  | 139, _ => ag139 e p w
  | 140, _ => ag140 e p w
  | 141, _ => ag141 e p w
  | 142, _ => ag142 e p w
  | 143, _ => ag143 e p w
  | 144, _ => ag144 e p w
  | 145, _ => ag145 e p w
  | 146, _ => ag146 e p w
  | 147, _ => ag147 e p w
  | 148, _ => ag148 e p w
  | 149, _ => ag149 e p w
  | 150, _ => ag150 e p w
  | 151, _ => ag151 e p w
  | 152, _ => ag152 e p w
  | 153, _ => ag153 e p w
  | 154, _ => ag154 e p w
  | 155, _ => ag155 e p w
  | 156, _ => ag156 e p w
  | 157, _ => ag157 e p w
  | 158, _ => ag158 e p w
  | n+159, h => absurd h (by omega)

def conv (r : H100AMV1E.Fila) : FilaA := ⟨r.suma, r.a, r.b, r.c⟩

theorem filas_map : H100AMV1E.filas.map conv = filasA := by rfl
theorem filas_cotas : H100AMV1E.filas.all (fun r => decide (r.a<159) && decide (r.b<159) && decide (r.c<159)) = true := by rfl
theorem pares_igual : H100AMV1E.paresAM = filasC := by rfl
theorem pares_cotas : H100AMV1E.paresAM.all (fun r => decide (r.1<159) && decide (r.2<159)) = true := by rfl

theorem lista_filas (v u : Nat → Int) (hv : ∀ i, i < 159 → v i = u i) :
    ∀ l : List H100AMV1E.Fila, l.all (fun r => decide (r.a<159) && decide (r.b<159) && decide (r.c<159)) = true →
      (H100AMV1E.cumpleFilas v l ↔ cumpleListaA u (l.map conv))
  | [], _ => by simp [H100AMV1E.cumpleFilas, cumpleListaA]
  | r::rs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [H100AMV1E.cumpleFilas, cumpleListaA, List.map_cons, cumpleA, conv]
    rw [hv r.a h.1.1.1, hv r.b h.1.1.2, hv r.c h.1.2, lista_filas v u hv rs h.2]

theorem lista_pares (v u : Nat → Int) (hv : ∀ i, i < 159 → v i = u i) :
    ∀ l : List (Nat × Nat), l.all (fun r => decide (r.1<159) && decide (r.2<159)) = true →
      (H100AMV1E.cumplePares v l ↔ cumpleListaC u l)
  | [], _ => by simp [H100AMV1E.cumplePares, cumpleListaC]
  | (a,b)::rs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [H100AMV1E.cumplePares, cumpleListaC]
    rw [hv a h.1.1, hv b h.1.2, lista_pares v u hv rs h.2]

theorem sistema_literal : H100AMV1E.sistema (sigma e p w) ↔ literal e p w := by
  unfold H100AMV1E.sistema literal
  rw [lista_filas _ _ (acuerdo e p w) _ filas_cotas, filas_map,
      lista_pares _ _ (acuerdo e p w) _ pares_cotas, pares_igual]

/-- Terminal propuesto en R-03: emisión ↔ verificador AM-v1 de 100 puertas con las hojas
    fijadas (e,p en 0–1, testigos positivos en 2–146, constantes del JSON v1 en 147–158). -/
theorem emision_v1 (he : 0<e) (hp : 0<p) :
    H11.Fuente.Emite e p ↔ ∃ w : Fin 145 → H21.Enunciado.Positivo, H100AMV1E.verificador (sigma e p w) := by
  rw [emision_literal e p he hp]
  exact exists_congr fun w => (sistema_literal e p w).symm.trans (H100AMV1E.equivalencia _).symm

theorem certificado_v1 :
    (∀ e p : Nat, 0<e → 0<p → (H11.Fuente.Emite e p ↔
       ∃ w : Fin 145 → H21.Enunciado.Positivo, H100AMV1E.verificador (sigma e p w))) ∧
    constV1 = constantesAM ∧
    H100AMV1E.puertas.length = 100 ∧
    (H100AMV1E.puertas.filter (fun g => g.suma)).length = 44 ∧
    H100AMV1E.paresV1.length = 128 :=
  ⟨fun e p he hp => emision_v1 e p he hp, constV1_eq, by rfl, by rfl, by rfl⟩

#print axioms emision_v1
#print axioms certificado_v1
end RevisorClaude
