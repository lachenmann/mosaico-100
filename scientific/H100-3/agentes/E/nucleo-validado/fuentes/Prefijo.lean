import PrefijoCrudo

namespace H12.Prefijo
open H100.Circuito

theorem puertos (σ : String → Int) :
    puertoL.eval σ = valor json σ 3098 ∧ puertoP.eval σ = valor json σ 3274 :=
  puertosDelCrudo σ

theorem lados (σ : String → Int) (i : Nat) (hi : i<378) :
    (extremosPrefijo i).1.eval σ = valor json σ (salidasJSON.leer i).1 ∧
    (extremosPrefijo i).2.eval σ = valor json σ (salidasJSON.leer i).2 :=
  ladosDelCrudo σ i hi

theorem prefijo_iff (σ : String → Int) :
    CumplePrefijo σ ↔ ∀ i < 378,
      valor json σ (salidasJSON.leer i).1 = valor json σ (salidasJSON.leer i).2 := by
  constructor <;> intro h i hi <;> have pair := lados σ i hi
  · exact pair.1.symm.trans ((h i hi).trans pair.2)
  · exact pair.1.trans ((h i hi).trans pair.2.symm)

#print axioms lados
#print axioms puertos
#print axioms prefijo_iff
end H12.Prefijo
