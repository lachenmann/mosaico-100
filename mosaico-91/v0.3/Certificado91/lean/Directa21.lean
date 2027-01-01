import Dispersa21
namespace E21.Directa
open E18.Cinta E17.Fichas E21.Dispersa
variable {S G : Type} (M : Motor S G) {ss : List S} {gs : List G}

theorem bienArista {i : Bool} {q x r y}
    (h : (q,x,r,y)∈aristas M ss gs i) : P M i q x r y := by
  simp only [aristas,List.mem_append,List.mem_map,List.mem_flatMap] at h
  rcases h with ((⟨a,_,e⟩|⟨a,_,e⟩)|⟨s,_,g,_,h⟩)
  · cases e;exact .antes
  · cases e;exact .hecho
  simp only [bloque,List.mem_cons] at h
  rcases h with e|e|h
  · cases e;exact .recibe
  · cases e;exact .adivina
  unfold real at h
  cases op : M.instr i s g with
  | none => simp [op] at h
  | some a =>
    obtain ⟨t,b,d⟩ := a
    cases d <;> rw [op] at h <;> simp only [List.mem_singleton] at h <;> cases h
    · exact .fija op
    · exact .der op
    · exact .izq op

theorem bienPrimera {o n e u} (h : (o,n,e,u)∈primeras M) :
    Regla (tabla M) o n e u := by
  simp only [primeras,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with a|a|a|a|a|a|a|a|a|a|a <;> cases a
  · exact .vacia
  · exact .origen _
  · exact .origen _
  · exact .copia ⟨_,B.dato,rfl⟩
  · exact .copia ⟨_,B.dato,rfl⟩
  · exact .copia ⟨_,B.ultimo,rfl⟩
  · exact .sigue (.copia ⟨_,B.dato,rfl⟩)
  · exact .sigue (.copia ⟨_,B.dato,rfl⟩)
  · exact .sigue (.copia ⟨_,B.ultimo,rfl⟩)
  · exact .sigue (.copia ⟨_,B.blanco,rfl⟩)
  · exact .sigue (.copia ⟨_,B.otro,rfl⟩)

theorem bien {o n e u} (h : (o,n,e,u)∈posibles M ss gs) :
    Regla (tabla M) o n e u := by
  simp only [posibles,List.mem_append,List.mem_flatMap,List.mem_map] at h
  rcases h with (((h|⟨l,hl,⟨q,x,r,y⟩,ha,h⟩)|⟨⟨q,x,r,y⟩,ha,h⟩)|⟨l,hl,g,_,z,hz,h⟩)|⟨x,_,z,hz,h⟩
  · exact bienPrimera M h
  · cases q <;> simp only [arranca,List.not_mem_nil,List.mem_singleton] at h
    cases h
    simp only [finales,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> exact .paso rfl (bienArista M ha)
  · cases h
    exact .sigue (.paso (bienArista M ha))
  · cases h
    simp only [finales,List.mem_cons,List.not_mem_nil,or_false] at hl
    simp only [cierres,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hl with rfl|rfl <;> exact .borraIni rfl rfl hz
  · cases h
    exact .borraSig (by simpa [cierres] using hz)

theorem sinFiltro [DecidableEq S] [DecidableEq G] (ss : List S) (gs : List G) :
    lista M ss gs = posibles M ss gs := by
  unfold lista
  apply List.filter_eq_self.mpr
  rintro ⟨o,n,e,u⟩ h
  exact (E18.Listado.prueba_iff M).mpr (bien M h)

#print axioms bienArista
#print axioms bien
#print axioms sinFiltro
end E21.Directa
