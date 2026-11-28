import PrefijoLectura
import Rangos

namespace H12.Prefijo
open H12.Aristas (ids)

noncomputable def pares (σ : String → Int) : List (Int×Int) :=
  ids.map (fun j => (m σ j,fprohib σ)) ++
    (List.range 40).flatMap (fun r =>
      [(x σ r 0,V σ 2*V σ 5),(x σ r 0,(b σ-1)*total σ (ceros r))])

theorem total_cotas (σ : String → Int) (ys : List Nat) (good : ∀ i ∈ ys, 0 ≤ m σ i) :
    0 ≤ total σ ys ∧ (∀ i ∈ ys, m σ i ≤ total σ ys) ∧
    ∀ f : Nat → Bool, 0 ≤ total σ (ys.filter f) ∧ total σ (ys.filter f) ≤ total σ ys := by
  induction ys with
  | nil => simp [total]
  | cons a ys ih =>
    have ha := good a (by simp)
    obtain ⟨h0,hmem,hf⟩ := ih (fun i h => good i (by simp [h]))
    have e : total σ (a::ys) = m σ a + total σ ys := by simp [total]
    rw [e]
    refine ⟨by omega,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with h|h
      · subst i; omega
      · have := hmem i h; omega
    · intro f
      obtain ⟨low,high⟩ := hf f
      cases hh : f a
      · simpa [List.filter,hh] using (show 0≤total σ (ys.filter f) ∧
          total σ (ys.filter f)≤m σ a+total σ ys by omega)
      · have ea : total σ (a::ys.filter f)=m σ a+total σ (ys.filter f) := by simp [total]
        simp only [List.filter,hh,ea]
        omega

theorem limites (σ : String → Int) (p : Perfil σ) (pos : HojasPositivas σ) :
    ∀ z ∈ pares σ, Intervalo (V σ 3) z.1 ∧ Intervalo (V σ 3) z.2 := by
  have mh (j : Nat) (hj : j ∈ ids) : 0≤m σ j := by
    have hj' : j<315 := List.mem_range.mp hj
    have v := pos (7+j) (by omega) (by omega)
    unfold m; omega
  obtain ⟨ks,mem,filtered⟩ := total_cotas σ ids mh
  have hh := pos 2 (by decide) (by decide)
  have ht := pos 4 (by decide) (by decide)
  have hr := pos 5 (by decide) (by decide)
  have hn := pos 3 (by decide) (by decide)
  rw [p.particion] at ks mem filtered
  intro z hz
  rw [pares,List.mem_append] at hz
  rcases hz with hm|hrg
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have v := H11.Rangos.bloquesPrevios (b σ) _ _ _ _ (m σ j) 0 0 hh rfl ht hr
      p.producto p.rectangulo (mh _ hj) (mem _ hj) (by decide) ks (by decide) hn
    exact ⟨⟨v.1,v.2.1⟩,⟨v.2.2.1,v.2.2.2.1⟩⟩
  · obtain ⟨r,hm,hz⟩ := List.mem_flatMap.mp hrg
    have hreg := List.mem_range.mp hm
    have xx := pos (322+5*r+0) (by omega) (by omega)
    have sl := pos (322+5*r+4) (by omega) (by omega)
    have xx0 : 0≤x σ r 0 := by unfold x; omega
    have hx := p.cotaX r hreg
    have v := H11.Rangos.bloquesPrevios (b σ) _ _ _ _ 0 (total σ (ceros r)) (x σ r 0)
      hh rfl ht hr p.producto p.rectangulo (by decide) ks (filtered _).1 (filtered _).2
      xx0 (by omega)
    obtain ⟨_,_,_,_,xl,xu,hl,hu,zl,zu⟩ := v
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact ⟨⟨xl,xu⟩,⟨hl,hu⟩⟩
    · exact ⟨⟨xl,xu⟩,⟨zl,zu⟩⟩

theorem banda_real (σ : String → Int) (p : Perfil σ) (pos : HojasPositivas σ) :
    V σ 522 = geoZ (V σ 3) 315 := by
  have hr := pos 2 (by decide) (by decide)
  have ht := pos 4 (by decide) (by decide)
  have div := p.producto
  have sz : 1<V σ 3 := by
    have hmul := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤V σ 4 by omega)
      (show 0≤b σ by unfold b; omega)
    rw [Int.mul_one,←div] at hmul
    unfold b at hmul; omega
  apply Int.eq_of_mul_eq_mul_left (show V σ 3-1≠0 by omega)
  exact p.banda.trans (geo_identidad _ _).symm

theorem columnasFormulas (σ : String → Int) (p : Perfil σ) (pos : HojasPositivas σ) :
    puertoL.eval σ = hornerZ (V σ 3) 0 ((pares σ).map Prod.fst) ∧
    puertoP.eval σ = hornerZ (V σ 3) 0 ((pares σ).map Prod.snd) := by
  obtain ⟨left,right⟩ := lecturaFormulas σ
  refine ⟨left.trans ?_,right.trans ?_⟩
  · simp [pares,secI,List.map_flatMap,List.map_map,Function.comp_def]
  · have ds : (pares σ).map Prod.snd = ids.map (fun _ => fprohib σ) ++ secD σ := by
      simp [pares,secD,List.map_flatMap,List.map_map,Function.comp_def]
    rw [ds]
    change _ = (ids.map (fun _ => fprohib σ) ++ secD σ).foldl _ 0
    rw [List.foldl_append]
    have band := horner_repetido (V σ 3) (fprohib σ) ids
    change hornerZ _ _ _ = hornerZ _ (hornerZ _ 0 _) _
    rw [band,banda_real σ p pos]
    rw [show ids.length=315 from List.length_range]

/-- Se caracteriza la disjunción de los dos puertos por las 395 guardas individuales. -/
theorem disjuncionFormulas (σ : String → Int) (w : Nat) (p : Perfil σ) (pos : HojasPositivas σ)
    (hN : V σ 3=((2^w:Nat):Int)) :
    Disj (puertoL.eval σ) (puertoP.eval σ) ↔
      (∀ j < 315, Disj (m σ j) (fprohib σ)) ∧
      (∀ r < 40, Disj (x σ r 0) (V σ 2*V σ 5)) ∧
      (∀ r < 40, Disj (x σ r 0) ((b σ-1)*total σ (ceros r))) := by
  obtain ⟨l,r⟩ := columnasFormulas σ p pos
  have bounds := limites σ p pos
  rw [hN] at bounds l r
  rw [l,r,horner_disj w _ _ _ (by decide) (by decide) bounds]
  have empty : Disj 0 0 := rfl
  simp only [empty,true_and,pares,List.forall_mem_append,List.forall_mem_map,
    H12.Aristas.ids,List.mem_range,List.forall_mem_flatMap,List.forall_mem_cons,
    List.not_mem_nil,false_implies,implies_true,and_true]
  grind

#print axioms limites
theorem tamanosFormulas (σ : String → Int) (p : Perfil σ) (pos : HojasPositivas σ) :
    0≤puertoL.eval σ ∧ 0≤puertoP.eval σ ∧ V σ 2*V σ 5 ≤ puertoP.eval σ := by
  obtain ⟨left,right⟩ := columnasFormulas σ p pos
  have bound := limites σ p pos
  have hN := pos 3 (by decide) (by decide)
  have a := horner_domina (V σ 3) 0 ((pares σ).map Prod.fst) (by omega) (by decide)
    (by intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; exact (bound q hq).1.1)
  have b' := horner_domina (V σ 3) 0 ((pares σ).map Prod.snd) (by omega) (by decide)
    (by intro z hz; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz; exact (bound q hq).2.1)
  have pertenece : (x σ 0 0,V σ 2*V σ 5) ∈ pares σ := by
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨0,List.mem_range.mpr (by decide),by simp⟩
  have pertenece' := List.mem_map_of_mem (f:=Prod.snd) pertenece
  rw [left,right]
  exact ⟨a.1,b'.1,b'.2 _ pertenece'⟩

#print axioms columnasFormulas
#print axioms disjuncionFormulas
end H12.Prefijo
