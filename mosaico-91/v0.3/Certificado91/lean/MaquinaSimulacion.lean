import MaquinaDespacho
import CarreraPasadas
import CarreraPrograma
import ComposicionPasos

namespace H12.Maquina
open H100.Interprete H100.InterpreteMemoria H11.Fuente H12.CarreraPrograma


/-- Una configuración externa se observa en 84 después de una pasada que validó la ROM.
    La relación solo habla de la memoria actual, de la instrucción indexada y del control. -/
def Representa (p n : Nat) (xs : List Bool) (pg : List Instruccion) (s : Config) (a : Estado) : Prop :=
  ∃ m trabajo i, lee m = s.r ∧ pg[s.pc]?=some i ∧ Destinos n i ∧
    a=⟨84,banco (despacho p n xs m trabajo i)⟩

private theorem tramoEstricto {a b : Estado} (dist : a ≠ b) (h : Llega a b) : H12.ComposicionPasos.Tramo a b := by
  cases h with
  | id => exact False.elim (dist rfl)
  | mas p q => exact ⟨_,p,q⟩

private theorem continuar {p n m j : Nat} {xs : List Bool} {pg : List Instruccion}
    (val : lista n n xs=some pg) (hj : j<n) (ini : Registros) (t : Instruccion) (res : Guardado)
    (h : R 84 ini 27 (retorno p n xs m j t res)) (b : Nat → Nat) (mem : lee m=b) :
    ∃ z, H12.ComposicionPasos.Tramo ⟨84,banco ini⟩ z ∧ Representa p n xs pg ⟨j,b⟩ z := by
  obtain ⟨i,look,bound⟩ := consulta val hj
  obtain ⟨nuevo,fin⟩ := siguientePasada p n xs m j t res pg i val hj look
  have dist : (⟨84,banco ini⟩:Estado) ≠ ⟨27,banco (retorno p n xs m j t res)⟩ :=
    fun eq => (by decide : (84:Nat) ≠ 27) (congrArg Estado.pc eq)
  obtain ⟨inter,paso1,ruta⟩ := tramoEstricto dist h
  exact ⟨_,⟨inter,paso1,ruta.trans fin⟩,m,nuevo,i,mem,look,bound,rfl⟩

private theorem leeEscribe (m r v : Nat) : lee (escribe m r v)=actualiza (lee m) r v := by
  funext j; exact lecturaTrasEscritura m r j v

private theorem leeIgual (m r : Nat) : lee (escribe m r (lee m r))=lee m := by
  funext j
  rw [lecturaTrasEscritura]
  by_cases h : j=r <;> simp [h]

/-- Simulación de un paso de la semántica pública bajo el invariante de despacho. -/
theorem pasoMacroLiteral (p n : Nat) (xs : List Bool) (pg : List Instruccion)
    (val : lista n n xs=some pg) (hp : 0<p) :
    H12.ComposicionPasos.PasoMacro pg p (Representa p n xs pg) := by
  intro s a rep
  obtain ⟨pc,b⟩ := s
  obtain ⟨m,t,i,mem,look,rango,rfl⟩ := rep
  change lee m=b at mem
  subst b
  change pg[pc]?=some i at look
  cases i with
  | halt =>
    have term : paso pg ⟨pc,lee m⟩=none := by simp [paso,look]
    rw [term]; obtain ⟨s,hs⟩ := halta p n xs m t; exact ⟨_,hs⟩
  | inc r u =>
    have term : paso pg ⟨pc,lee m⟩=some (⟨u,actualiza (lee m) r (lee m r+1)⟩,none) := by simp [paso,look]
    rw [term]; simp only [reduceCtorEq,ite_false]
    exact continuar val rango _ t ⟨0,0,0,0⟩ (avanzaInc p n xs m r u t) _ (leeEscribe m r (lee m r+1))
  | dec r u v =>
    obtain ⟨hu,hv⟩ := rango
    by_cases hz : lee m r=0
    · have term : paso pg ⟨pc,lee m⟩=some (⟨u,lee m⟩,none) := by simp [paso,look,hz]
      rw [term]; simp only [reduceCtorEq,ite_false]
      exact continuar val hu _ t ⟨0,0,0,v⟩ (avanzaDecCero p n xs m r u v t hz) _ (by
        simpa only [hz] using leeIgual m r)
    · have term : paso pg ⟨pc,lee m⟩=some (⟨v,actualiza (lee m) r (lee m r-1)⟩,none) := by simp [paso,look,hz]
      rw [term]; simp only [reduceCtorEq,ite_false]
      exact continuar val hv _ t ⟨0,0,u,0⟩ (avanzaDecPos p n xs m r u v t (by omega)) _ (leeEscribe m r _)
  | out r u =>
    by_cases hit : lee m r=p
    · have term : paso pg ⟨pc,lee m⟩=some (⟨u,lee m⟩,some p) := by simp [paso,look,hit,Nat.ne_of_gt hp]
      rw [term]; simp only [ite_true]
      exact outAcierta p n xs m r u t hit
    · let evento : Option Nat := if lee m r=0 then none else some (lee m r)
      have term : paso pg ⟨pc,lee m⟩=some (⟨u,lee m⟩,evento) := by simp [paso,look,evento]
      have falla : evento≠some p := by dsimp [evento]; split <;> simp_all
      rw [term]; simp only [ite_eq_right falla]
      exact continuar val rango _ t ⟨0,0,0,0⟩ (outContinua p n xs m r u t hit) _ (leeIgual m r)

/-- Equivalencia completa entre emisión v1 y aceptación del intérprete literal. -/
theorem emite_iff_acepta (e p : Nat) (he : 0<e) (hp : 0<p) :
    Emite e p ↔ ∃ b, Llega ⟨0,banco (inicial e p)⟩ ⟨211,b⟩ := by
  cases hd : decodifica e with
  | none =>
    obtain ⟨noem,noacc⟩ := codigoInvalidoNuncaAcepta e p he hd
    exact ⟨fun h => False.elim (noem h),fun ⟨b,h⟩ => False.elim (noacc b h)⟩
  | some pg =>
    have h := parserCompleto e p he
    rw [hd] at h
    obtain ⟨n,xs,t,_,hn,val,seg⟩ := h
    obtain ⟨i,look,rango⟩ := consulta val hn
    rw [look] at seg
    have rep : Representa p n xs pg H11.Fuente.inicial ⟨84,banco (despacho p n xs 0 t i)⟩ :=
      ⟨0,t,i,funext memoriaInicial,look,rango,rfl⟩
    have equiv : Emite e p ↔ H12.ComposicionPasos.Hasta pg p H11.Fuente.inicial := by
      rw [H12.ComposicionPasos.proximaEmision]
      constructor
      · rintro ⟨q,hq,route⟩; rw [hd] at hq; cases hq; exact route
      · exact fun route => ⟨pg,hd,route⟩
    have simulacion := pasoMacroLiteral p n xs pg val hp
    have desdeInicio : H12.ComposicionPasos.Acepta ⟨0,banco (inicial e p)⟩ ↔
        H12.ComposicionPasos.Acepta ⟨84,banco (despacho p n xs 0 t i)⟩ := H12.ComposicionPasos.transporteInicial seg
    exact equiv.trans (Iff.trans ⟨H12.ComposicionPasos.completo simulacion rep,H12.ComposicionPasos.correcto simulacion rep⟩ desdeInicio.symm)

#print axioms pasoMacroLiteral
#print axioms emite_iff_acepta
end H12.Maquina
