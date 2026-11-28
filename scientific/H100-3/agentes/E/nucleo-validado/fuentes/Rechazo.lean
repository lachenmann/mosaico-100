import AristasDesdeJSON

namespace H2.Rechazo
open H100.Circuito H12.Aristas H12.Prefijo H12.Corte
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def trampa (l : Nat) : Bool := [137,154,170,183,198,210,212].contains l
def muerta (j : Nat) : Bool := decide (j<315) && trampa (arista j).destino
def fija (i : Nat) : Bool := decide (7≤i ∧ i<322) && muerta (i-7)

theorem cerrada : ids.all (fun j => !trampa (arista j).origen ||
    decide ((arista j).destino=212)) = true := by decide
theorem terminal : desde 212=[] := by decide
theorem cardinal : (ids.filter muerta).length=20 := by decide

private theorem noNeg (f : Nat → Int) (xs : List Nat) (h : ∀ j∈xs, 0≤f j) :
    0≤(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons]; omega

private theorem ceroDeSuma (f : Nat → Int) (xs : List Nat) (h : ∀ j∈xs, 0≤f j)
    (z : (xs.map f).sum=0) (j : Nat) (hj : j∈xs) : f j=0 := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht (u : Nat) (hu : u∈xs) := h u (by simp [hu])
    have hb := noNeg f xs ht
    simp only [List.map_cons,List.sum_cons] at z
    rcases List.mem_cons.mp hj with rfl|htj
    · omega
    · exact ih ht (by omega) htj

private theorem sumaCeros (f : Nat → Int) (xs : List Nat) (h : ∀ j∈xs, f j=0) :
    (xs.map f).sum=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,h x (by simp),ih (fun j hj => h j (by simp [hj])),Int.zero_add]

theorem testigoFijo (e p : Int) (w : Fin 593 → Int) (hw : ∀ j, 0<w j)
    (cs : satisface json salidasJSON (Asignacion e p w)) (j : Nat) (hj : muerta j=true) :
    w ⟨5+j,by simp only [muerta,Bool.and_eq_true,decide_eq_true_eq] at hj; omega⟩=1 := by
  let σ := Asignacion e p w
  have perfil := (json_perfil σ).mp (fun i hi => cs i (by omega))
  have pos (i : Nat) (lo : 2≤i) (hi : i<595) : 0<V σ i := by
    rw [show V σ i=w ⟨i-2,by omega⟩ from hoja e p w i lo hi]
    apply hw
  have mn (k : Nat) (hk : k∈ids) : 0≤m σ k := by
    have hz : k<315 := List.mem_range.mp hk
    unfold m
    have := pos (7+k) (by omega) (by omega)
    omega
  have bn : b σ≠0 := by have := pos 2 (by decide) (by decide); unfold b; omega
  have agua (l : Nat) (hl : l<213) (ha : l≠211) (hb : l≠0)
      (hs : ∀ k∈desde l, m σ k=0) (u : Nat) (hu : u∈hacia l) : m σ u=0 := by
    have fl := perfil.etiquetas l hl
    have salida : total σ (desde l)=0 := sumaCeros _ _ hs
    simp [ha,hb,salida] at fl
    have z : total σ (hacia l)=0 := by
      have hprod : b σ*total σ (hacia l)=0 := by omega
      exact (Int.mul_eq_zero.mp hprod).resolve_left bn
    exact ceroDeSuma _ _ (fun k hk => mn k (List.mem_filter.mp hk).1) z u hu
  have directa (k : Nat) (hk : k∈ids) (hd : (arista k).destino=212) : m σ k=0 := by
    refine agua 212 (by decide) (by decide) (by decide) ?_ k ?_
    · simp [terminal]
    · exact List.mem_filter.mpr ⟨hk,by simp [hd]⟩
  simp only [muerta,Bool.and_eq_true,decide_eq_true_eq] at hj
  have mem : j∈ids := List.mem_range.mpr hj.1
  have hd := hj.2
  have lista : (arista j).destino ∈ [137,154,170,183,198,210,212] := by simpa [trampa] using hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at lista
  have hz : m σ j=0 := by
    refine agua (arista j).destino (by omega) (by omega) (by omega) ?_ j ?_
    · intro k hk
      obtain ⟨hmem,ho⟩ := List.mem_filter.mp hk
      have eq : (arista k).origen=(arista j).destino := by simpa using ho
      have tab := List.all_eq_true.mp cerrada k hmem
      simp [eq,hd] at tab
      exact directa k hmem tab
    · exact List.mem_filter.mpr ⟨mem,by simp⟩
  unfold m at hz
  have eq := hoja e p w (7+j) (by omega) (by omega)
  change V σ (7+j)=_ at eq
  rw [eq] at hz
  have heq : (⟨7+j-2,by omega⟩ : Fin 593)=⟨5+j,by omega⟩ := Fin.ext (by dsimp; omega)
  rw [heq] at hz
  omega

#print axioms testigoFijo
end H2.Rechazo
