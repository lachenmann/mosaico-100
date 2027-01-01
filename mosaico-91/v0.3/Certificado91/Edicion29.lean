import Cierre28
/- Etiquetas de la v0.2, identificadores de v0.1 y operandos.
   SPDX-License-Identifier: GPL-3.0-only -/
namespace E29
open E27.Resultado H21.Enunciado M92.AM
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

structure Registro where
  nueva : Nat
  anterior : Nat
  fila : FilaA

def edicion : List Registro := [
  ⟨1,1,⟨true,110,5,2⟩⟩,
  ⟨2,2,⟨false,1,1,41⟩⟩,
  ⟨3,4,⟨false,0,41,42⟩⟩,
  ⟨4,5,⟨true,42,6,2⟩⟩,
  ⟨5,6,⟨false,2,7,3⟩⟩,
  ⟨6,7,⟨false,3,8,4⟩⟩,
  ⟨7,8,⟨false,9,2,43⟩⟩,
  ⟨8,9,⟨true,43,106,44⟩⟩,
  ⟨9,10,⟨true,9,4,44⟩⟩,
  ⟨10,11,⟨true,107,45,2⟩⟩,
  ⟨11,12,⟨false,45,10,46⟩⟩,
  ⟨12,13,⟨true,13,42,47⟩⟩,
  ⟨13,14,⟨true,10,11,7⟩⟩,
  ⟨14,15,⟨true,12,13,48⟩⟩,
  ⟨15,16,⟨false,111,9,48⟩⟩,
  ⟨16,17,⟨false,3,114,49⟩⟩,
  ⟨17,18,⟨false,2,113,50⟩⟩,
  ⟨18,19,⟨true,112,50,51⟩⟩,
  ⟨19,20,⟨true,51,49,52⟩⟩,
  ⟨20,21,⟨false,12,52,14⟩⟩,
  ⟨21,22,⟨false,5,44,53⟩⟩,
  ⟨22,23,⟨false,4,14,54⟩⟩,
  ⟨23,24,⟨true,54,9,55⟩⟩,
  ⟨24,25,⟨false,4,55,56⟩⟩,
  ⟨25,26,⟨true,56,12,57⟩⟩,
  ⟨26,27,⟨false,4,53,58⟩⟩,
  ⟨27,28,⟨true,58,10,59⟩⟩,
  ⟨28,29,⟨false,4,59,60⟩⟩,
  ⟨29,30,⟨true,60,13,61⟩⟩,
  ⟨30,31,⟨false,3,40,62⟩⟩,
  ⟨31,32,⟨true,62,46,47⟩⟩,
  ⟨32,33,⟨false,107,61,63⟩⟩,
  ⟨33,34,⟨true,57,63,64⟩⟩,
  ⟨34,35,⟨true,107,64,65⟩⟩,
  ⟨35,36,⟨false,64,65,66⟩⟩,
  ⟨36,37,⟨false,15,15,67⟩⟩,
  ⟨37,38,⟨false,16,16,68⟩⟩,
  ⟨38,39,⟨false,66,68,69⟩⟩,
  ⟨39,40,⟨false,4,17,70⟩⟩,
  ⟨40,41,⟨false,64,70,16⟩⟩,
  ⟨41,42,⟨true,106,69,67⟩⟩,
  ⟨42,43,⟨false,18,18,71⟩⟩,
  ⟨43,44,⟨false,19,19,72⟩⟩,
  ⟨44,45,⟨false,69,72,73⟩⟩,
  ⟨45,46,⟨true,106,73,71⟩⟩,
  ⟨46,47,⟨false,64,20,19⟩⟩,
  ⟨47,48,⟨true,15,19,74⟩⟩,
  ⟨48,49,⟨false,74,74,75⟩⟩,
  ⟨49,50,⟨true,106,76,75⟩⟩,
  ⟨50,51,⟨false,21,21,77⟩⟩,
  ⟨51,52,⟨false,22,22,78⟩⟩,
  ⟨52,53,⟨false,76,78,79⟩⟩,
  ⟨53,54,⟨true,106,79,77⟩⟩,
  ⟨54,55,⟨false,19,23,22⟩⟩,
  ⟨55,56,⟨false,24,24,80⟩⟩,
  ⟨56,57,⟨false,25,25,81⟩⟩,
  ⟨57,58,⟨false,76,81,82⟩⟩,
  ⟨58,59,⟨true,106,82,80⟩⟩,
  ⟨59,60,⟨true,106,83,74⟩⟩,
  ⟨60,61,⟨false,83,82,84⟩⟩,
  ⟨61,62,⟨true,107,85,84⟩⟩,
  ⟨62,63,⟨false,84,85,86⟩⟩,
  ⟨63,64,⟨false,26,26,87⟩⟩,
  ⟨64,65,⟨false,27,27,88⟩⟩,
  ⟨65,66,⟨false,86,88,89⟩⟩,
  ⟨66,67,⟨true,106,89,87⟩⟩,
  ⟨67,68,⟨false,78,28,25⟩⟩,
  ⟨68,69,⟨false,24,29,90⟩⟩,
  ⟨69,70,⟨true,90,22,27⟩⟩,
  ⟨70,71,⟨false,22,30,91⟩⟩,
  ⟨71,72,⟨true,64,91,27⟩⟩,
  ⟨72,73,⟨false,31,31,92⟩⟩,
  ⟨73,74,⟨false,32,32,93⟩⟩,
  ⟨74,75,⟨false,76,93,94⟩⟩,
  ⟨75,76,⟨true,106,94,92⟩⟩,
  ⟨76,77,⟨false,64,33,95⟩⟩,
  ⟨77,78,⟨true,57,95,32⟩⟩,
  ⟨78,79,⟨true,32,34,21⟩⟩,
  ⟨79,80,⟨true,15,96,19⟩⟩,
  ⟨80,81,⟨false,96,96,97⟩⟩,
  ⟨81,82,⟨true,97,98,76⟩⟩,
  ⟨82,83,⟨false,96,32,99⟩⟩,
  ⟨83,84,⟨true,99,100,31⟩⟩,
  ⟨84,85,⟨false,98,36,101⟩⟩,
  ⟨85,86,⟨false,4,35,102⟩⟩,
  ⟨86,87,⟨true,101,102,100⟩⟩,
  ⟨87,88,⟨false,109,37,103⟩⟩,
  ⟨88,89,⟨true,108,104,103⟩⟩,
  ⟨89,90,⟨false,104,102,105⟩⟩,
  ⟨90,91,⟨true,105,38,98⟩⟩,
  ⟨91,92,⟨true,38,39,102⟩⟩]

def previa (n : Nat) := if n ≤ 2 then n else n+1
def actual (n : Nat) := if n ≤ 2 then n else n-1

theorem rotulos : edicion.map Registro.nueva = (List.range 91).map Nat.succ := by rfl
theorem empareja :
    edicion.map Registro.anterior = (edicion.map Registro.nueva).map previa := by rfl
theorem sinHueco {n : Nat} (hn : 1 ≤ n) (hm : n ≤ 91) :
    1 ≤ previa n ∧ previa n ≤ 92 ∧ previa n ≠ 3 ∧ actual (previa n) = n := by
  by_cases h : n ≤ 2 <;> simp [previa,actual,h] <;> omega
theorem inversa {n : Nat} (hn : 1 ≤ n) (hm : n ≤ 92) (h3 : n ≠ 3) :
    1 ≤ actual n ∧ actual n ≤ 91 ∧ previa (actual n) = n := by
  by_cases h : n ≤ 2
  · simp [previa,actual,h] <;> omega
  · have hi : ¬ n ≤ 3 := by omega
    simp [previa,actual,h,hi] <;> omega

theorem identidad : edicion.map Registro.fila = E27.Formal.filas := by rfl
theorem cuenta : edicion.length = 91 ∧
    (edicion.filter (fun t => t.fila.suma)).length = 38 ∧
    (edicion.filter (fun t => !t.fila.suma)).length = 53 := ⟨rfl,rfl,rfl⟩

def admite (e p : Nat) : Prop :=
  ∃ y : Fin 104 → Positivo, ∀ t ∈ edicion,
    E28.ecuacion (E27.Formal.valorN mosaico e p y) t.fila

theorem coincide (e p : Nat) : admite e p ↔ mosaico.admite e p := by
  rw [E28.porEntrada, ← identidad]
  unfold admite
  apply exists_congr
  intro y
  constructor
  · intro h r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact h t ht
  · exact fun h t ht => h t.fila (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem porSecciones (W : Nat → Prop) (h : FJ10.Cinta.CE W) :
    ∃ e, 0 < e ∧ ∀ p, 0 < p → (W p ↔ admite e p) := by
  obtain ⟨e,he,hw⟩ := universal91 W h
  exact ⟨e,he,fun p hp => (hw p hp).trans (coincide e p).symm⟩

theorem imagen (e p : Nat) : admite e p ↔
    ∃ i r : Nat, 0<i ∧ 0<r ∧ H11.Fuente.Emite i r ∧ e*(p*p)=2*Etapa15.q i*(r*r) :=
  (coincide e p).trans (E28.imagenTotal e p)

#print axioms rotulos
#print axioms empareja
#print axioms sinHueco
#print axioms inversa
#print axioms identidad
#print axioms cuenta
#print axioms coincide
#print axioms porSecciones
#print axioms imagen
end E29
