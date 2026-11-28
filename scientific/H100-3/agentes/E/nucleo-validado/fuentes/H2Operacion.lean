import H2Escaner

namespace H2.Operacion
open H2.BitsE H2.FichasE H2.FilaE H2.Escaner
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def modo (m : Fin 3) : Estado := if m.val=0 then .acarreo else if m.val=1 then .prestamo else .cero
def cabBits (pc : Nat) : List Bool → List Nat
  | [] => []
  | b::bs => (5+2*pc+b.toNat)::normales bs
def otroBits : List Bool → List Nat
  | [] => []
  | b::bs => (3+b.toNat)::normales bs

theorem actua (m : Fin 3) (b : Bool) :
    digito m b.toNat = (paso (modo m) b).map (fun (q,c) => (c.toNat,estado q)) := by decide +revert
theorem inicia (m : Fin 3) (b : Bool) :
    sigue (espera m 1) (3+b.toNat) = (paso (modo m) b).map
      (fun (q,c) => (estado q,3+c.toNat)) := by decide +revert

theorem palabraMarcada (m : Fin 3) (x : Bloque) (despues : List Bloque) :
    escanea (espera m 1) (marcado x ++ bandas despues) =
      (cruza (modo m) (x.1::x.2)).map (fun ys => otroBits ys ++ bandas despues) := by
  change escanea _ ((3+x.1.toNat)::(normales x.2 ++ bandas despues))=_
  rw [escanea,inicia]
  cases hp : paso (modo m) x.1 with
  | none => simp [cruza,hp]
  | some z =>
    obtain ⟨r,c⟩ := z
    simp only [Option.map_some,activo,cruza,hp]
    cases cruza r x.2 <;> rfl

def accion (m : Fin 3) (r dst : Nat) (b : Bool) (ns : List Nat) : Option (List Nat) :=
  match if r=0 then digito m b.toNat else some (b.toNat,espera m r) with
  | none => none
  | some (v,q) => (escanea q ns).map ((5+2*dst+v)::·)

theorem primero (m : Fin 3) (dst : Nat) (x : Bloque) (despues : List Bloque) :
    accion m 0 dst x.1 (normales x.2 ++ bandas despues) =
      (cruza (modo m) (x.1::x.2)).map (fun ys => cabBits dst ys ++ bandas despues) := by
  simp only [accion,ite_true,actua,cruza]
  cases h : paso (modo m) x.1 with
  | none => rfl
  | some z =>
    obtain ⟨r,c⟩ := z
    change ((escanea (estado r) (normales x.2 ++ bandas despues)).map
       (fun cs => (5+2*dst+c.toNat)::cs))=_
    rw [activo]
    cases cruz : cruza r x.2 <;> simp [cruz,ante,cabBits]

theorem posterior (m : Fin 3) (dst : Nat) (x operado : Bloque) (antes despues : List Bloque)
    (hr : antes.length+1≤39) :
    accion m (antes.length+1) dst x.1
       (normales x.2 ++ bandas (antes ++ operado::despues)) =
    (cruza (modo m) (operado.1::operado.2)).map (fun ys =>
      cabBits dst (x.1::x.2) ++ bandas antes ++ otroBits ys ++ bandas despues) := by
  have pre := esperaPalabra m ⟨antes.length,by omega⟩ x.2
  have skip := saltaRegistros m 0 antes (by omega)
  simp only [Nat.add_zero,Nat.zero_add] at skip
  have cp := concatena pre skip
  have pos : 0<espera m (antes.length+1) := by unfold espera; omega
  have v := atraviesa cp pos (marcado operado ++ bandas despues)
  simp only [accion, Nat.add_one_ne_zero, ite_false]
  have forma : normales x.2 ++ bandas (antes ++ operado::despues) =
      (normales x.2 ++ bandas antes) ++ (marcado operado ++ bandas despues) := by
    simp [bandas,List.append_assoc]
  rw [forma,v,palabraMarcada]
  cases cruza (modo m) (operado.1::operado.2) with
  | none => rfl
  | some ys => simp [cabBits,List.append_assoc]

def Ramas (rs : List (Nat × Nat)) (ns ys : List Nat) : Prop :=
  ∃ e s ss, 0<e ∧ (e,s)∈rs ∧ escanea e ns=some ss ∧ ys=s::ss

private theorem cotaCab (pc : Fin 213) (b : Bool) :
    (cabecera (5+2*pc.val+b.toNat)).all (fun r => decide (r.1≤122))=true := by decide +revert

theorem filaFisica (pc : Fin 213) (b : Bool) (ns ys : List Nat) (hne : ns≠[])
    (hcol : ∀ n∈ns, 0<n ∧ n≤4) :
    Lee (fun f => f∈literal) 0 ((5+2*pc.val+b.toNat)::ns) ys ↔
      Ramas (cabecera (5+2*pc.val+b.toNat)) ns ys := by
  have ar := cabeceraFisica (pc:=pc.val) (b:=b.toNat) (hp:=pc.isLt) (hb:=by cases b <;> decide)
  have card (e s) (h : (e,s)∈cabecera (5+2*pc.val+b.toNat)) : e≤122 :=
    of_decide_eq_true (List.all_eq_true.mp (cotaCab pc b) (e,s) h)
  constructor
  · intro h
    cases h with
    | @paso w e n s _ ss hf cola =>
      have hh := (ar e s).mp (by simpa [Nat.add_assoc] using hf)
      simp only [←Nat.add_assoc] at hh
      have he : 0<e := by
        cases ns with
        | nil => contradiction
        | cons t ts =>
          by_cases hz : e=0
          · subst e; exact False.elim (noInteriorCero (hcol t (by simp)).2 cola)
          · omega
      exact ⟨e,s,ss,he,hh,(fisicoEscaner ns ss e ⟨he,card _ _ hh⟩ hne hcol).mp cola,rfl⟩
  · rintro ⟨e,s,ss,he,ht,hq,rfl⟩
    apply Lee.paso (e:=e)
    · simpa [Nat.add_assoc] using (ar e s).mpr (by simpa [Nat.add_assoc] using ht)
    · exact (fisicoEscaner ns ss e ⟨he,card _ _ ht⟩ hne hcol).mpr hq

theorem ramaFrontera (q s : Nat) (hq : 0<q) (ns ys : List Nat) :
    Ramas (frontera q s) ns ys ↔ (escanea q ns).map (s::·)=some ys := by
  constructor
  · rintro ⟨e,t,ss,he,ht,hs,rfl⟩
    have eq : e=q ∧ t=s := by unfold frontera at ht; split at ht <;> simp at ht <;> grind
    obtain ⟨rfl,rfl⟩ := eq
    simp [hs]
  · intro h
    cases eq : escanea q ns with
    | none => simp [eq] at h
    | some ss =>
      simp [eq] at h
      exact ⟨q,s,ss,hq,by unfold frontera; split <;> simp,eq,h.symm⟩

theorem ramaAccion (m : Fin 3) (r dst : Nat) (b : Bool) (ns ys : List Nat) :
    Ramas (comienzo m r dst b.toNat) ns ys ↔ accion m r dst b ns=some ys := by
  unfold comienzo accion
  by_cases hr : r=0
  · simp only [hr,ite_true,actua]
    cases eq : paso (modo m) b with
    | none => simp [Ramas]
    | some z =>
      obtain ⟨q,c⟩ := z
      exact ramaFrontera _ _ (by change 0<estado q; cases q <;> decide) ns ys
  · simp only [hr,ite_false]
    exact ramaFrontera _ _ (by unfold espera; omega) ns ys

def instruccion (pc : Fin 213) (b : Bool) (ns ys : List Nat) : Prop :=
  match H100.Interprete.programa pc with
  | some (.inc r j) => accion 0 r j b ns=some ys
  | some (.dec r z j) => accion 2 r z b ns=some ys ∨ accion 1 r j b ns=some ys
  | some (.salta j) => ys=(5+2*j+b.toNat)::ns
  | some .acepta => ys=0::(ns.map (fun _ => 0))
  | _ => False

private theorem unionRamas (a b : List (Nat × Nat)) (ns ys : List Nat) :
    Ramas (a++b).eraseDups ns ys ↔ Ramas a ns ys ∨ Ramas b ns ys := by
  unfold Ramas
  simp only [List.mem_eraseDups,List.mem_append]
  constructor
  · rintro ⟨e,s,ss,hp,ha|hb,hs,hy⟩
    · exact Or.inl ⟨e,s,ss,hp,ha,hs,hy⟩
    · exact Or.inr ⟨e,s,ss,hp,hb,hs,hy⟩
  · rintro (⟨e,s,ss,hp,ha,hs,hy⟩|⟨e,s,ss,hp,hb,hs,hy⟩)
    · exact ⟨e,s,ss,hp,Or.inl ha,hs,hy⟩
    · exact ⟨e,s,ss,hp,Or.inr hb,hs,hy⟩

theorem pasoInterprete (pc : Fin 213) (b : Bool) (ns ys : List Nat) (hne : ns≠[])
    (hcol : ∀ n∈ns, 0<n ∧ n≤4) :
    Lee (fun f => f∈literal) 0 ((5+2*pc.val+b.toNat)::ns) ys ↔ instruccion pc b ns ys := by
  rw [filaFisica pc b ns ys hne hcol]
  have bit : b.toNat<2 := by cases b <;> decide
  have div : (5+2*pc.val+b.toNat-5)/2=pc.val := by omega
  have mod : (5+2*pc.val+b.toNat-5)%2=b.toNat := by omega
  simp only [cabecera,div,mod,instruccion]
  cases h : H100.Interprete.programa pc with
  | none => simp [Ramas]
  | some a =>
    cases a with
    | inc r j => exact ramaAccion 0 r j b ns ys
    | dec r z j =>
      rw [unionRamas]
      exact or_congr (ramaAccion 2 r z b ns ys) (ramaAccion 1 r j b ns ys)
    | salta j => rw [ramaFrontera _ _ (by decide),escaneaCopia _ hcol]; simp [eq_comm]
    | acepta =>
      have r := atraviesa (borraColores ns hcol) (by decide) []
      have hs : escanea 5 ns=some (ns.map (fun _ => 0)) := by simpa [escanea,finaliza] using r
      rw [ramaFrontera _ _ (by decide),hs]; simp [eq_comm]
    | rechaza => simp [Ramas]

#print axioms primero
#print axioms posterior
#print axioms filaFisica
#print axioms pasoInterprete
end H2.Operacion
