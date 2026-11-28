import MontajeAritmetica
import PrefijoEnlace

namespace H12.Montaje
open H12.Proyeccion H12.Corte H12.Hojas521 H12.Aristas H12.Prefijo
open H100.Circuito H100.Circuito.Sufijo H100.Interprete

theorem aritmeticaConstruida (c : Corrida) : Aritmetica (eta c) := by
  have pr := aritmeticaExp c
  simpa only [AritmeticaExp,Aritmetica,(puertos (eta c)).1,(puertos (eta c)).2] using pr

theorem circuitoDePaquete (c : Corrida) : admite json salidasJSON (c.e:Int) (c.p:Int) := by
  apply Proyeccion.extiende
  refine ⟨fun j => (codifica (asigna c) j).val,fun j => (codifica (asigna c) j).property,?_,?_⟩
  · exact (json_perfil (eta c)).mpr (perfilConstruido c)
  · exact aritmeticaConstruida c

theorem circuitoDeTrayectoria (e p : Nat) (h : ∃ b, Llega ⟨0,Aristas.inicial e p⟩ ⟨211,b⟩) :
    admite json salidasJSON (e:Int) (p:Int) := by
  obtain ⟨d,n,M,X,V,u,ancho,_,pk⟩ := paqueteDeTrayectoria e p h
  exact circuitoDePaquete ⟨e,p,d,n,M,X,V,u,ancho,pk⟩

#print axioms circuitoDeTrayectoria
end H12.Montaje
