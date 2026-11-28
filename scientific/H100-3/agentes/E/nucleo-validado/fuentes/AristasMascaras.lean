import AristasCamino

namespace H12.Aristas
open H100.Interprete (Estado Banco Llega)
open H11.Trayectoria (Ejecucion sale llega)
open H11.Balance (pack mascara ultimo)
open H11.REGSublistas (Elegida Mascaras)
open H11.REGDigitos (digito seleccion)

private theorem filtraUnica (j : Nat) (hj : j∈ids) :
    ids.filter (fun k => decide (k=j)) = [j] := by
  rw [List.filter_eq]
  have nodup : ids.Nodup := List.nodup_range
  rw [nodup.count_of_mem hj]
  rfl

def marca (B n : Nat) (f : Nat → Nat) (j : Nat) :=
  mascara B n (fun k i => decide (k=f i)) j

theorem fabricaMascaras (d n : Nat) (f : Nat → Nat) (ancho : 315<2^(d+1))
    (miembro : ∀ i, i<n → f i∈ids) :
    let B := 2^(d+1)
    Mascaras (d+1) n ids (marca B n f) ∧ Elegida B n ids (marca B n f) f := by
  let B := 2^(d+1)
  let M := marca B n f
  let g := fun j i => if j=f i then 1 else 0
  have grande : 1<B := by dsimp [B]; omega
  have hm (j : Nat) : M j = pack B n (g j) := by
    unfold M marca mascara
    apply H11.Balance.extPack
    intro i _
    by_cases h : j=f i <;> simp [g,h]
  have rep (j : Nat) : pack B (n+1) (ultimo n (g j) 0) = M j := by
    simpa [hm] using H11.Balance.anexa B n 0 (g j)
  have cota (j i : Nat) (_ : i<n+1) : ultimo n (g j) 0 i < B := by
    dsimp [ultimo,g]; split <;> (first | omega | split <;> omega)
  have rango (j : Nat) : M j < B^(n+1) := by
    rw [←rep]; exact H11.REGDigitos.rangoPack _ _ _ (by omega) (cota j)
  have cifra (j i : Nat) (hi : i<n+1) : digito B (M j) i = ultimo n (g j) 0 i := by
    rw [←rep]; exact H11.REGDigitos.cifraPack _ _ _ (by omega) (cota j) i hi
  have elegido (i : Nat) (hi : i<n) :
      ids.filter (fun j => seleccion B M j i) = [f i] := by
    have he : (fun j => seleccion B M j i) = (fun j => decide (j=f i)) := by
      funext j
      unfold seleccion
      rw [cifra j i (by omega)]
      by_cases h : j=f i <;> simp [ultimo,show i≠n by omega,g,h]
    rw [he]; exact filtraUnica _ (miembro i hi)
  refine ⟨⟨grande,?_,fun j _ => rango j,?_,?_⟩,elegido⟩
  · simpa [ids,B] using ancho
  · intro j _
    apply (H11.REGDigitos.arista (d+1) n (M j) grande (rango j)).mpr
    constructor
    · intro i hi
      rw [cifra _ _ (by omega)]
      simp only [ultimo,ite_eq_right (show i≠n by omega),g]
      split <;> decide
    · rw [cifra _ _ (by omega)]; simp [ultimo]
  · rw [←H11.REGDigitos.unidades B n]
    apply (H11.Balance.eligeUna B n ids (fun j i => decide (j=f i))
      (by simpa [ids,B] using ancho) grande).mpr
    exact fun i hi => ⟨f i,filtraUnica _ (miembro i hi)⟩

theorem transporta {f g : Nat → Nat} {n k l : Nat} {I : Banco} {x y : Nat → Banco}
    (feq : ∀ i, i<n → g i=f i) (xeq : ∀ i, i≤n → y i=x i)
    (ej : Ejecucion (fun i => arista (f i)) n k l I x) :
    Ejecucion (fun i => arista (g i)) n k l I y := by
  refine ⟨?_,(xeq 0 (by omega)).trans ej.2.1,?_⟩
  · intro i hi
    have z := ej.1 i hi
    have S : sale (fun i => arista (g i)) n l i = sale (fun i => arista (f i)) n l i := by
      by_cases e : i=n
      · simp [sale,e]
      · simp [sale,e,feq i (by omega)]
    have L : llega (fun i => arista (g i)) k i = llega (fun i => arista (f i)) k i := by
      cases i with
      | zero => rfl
      | succ i => simp [llega,feq i (by omega)]
    exact S.trans (z.trans L.symm)
  · intro i hi
    change H11.Balance.paso (arista (g i)).op (y i) (y (i+1))
    rw [feq i hi,xeq i (by omega),xeq (i+1) (by omega)]
    exact ej.2.2 i hi

private theorem crece (op : H11.Balance.Op) (a b : Banco)
    (h : H11.Balance.paso op a b) (r : Nat) : b r ≤ a r+1 := by
  cases op with
  | salto => obtain rfl := h; omega
  | cero j => obtain ⟨_,rfl⟩ := h; omega
  | inc j => obtain rfl := h; dsimp; split <;> omega
  | dec j => obtain ⟨_,rfl⟩ := h; dsimp; split <;> omega

private theorem conserva (j : Nat) (hj : j∈ids) (a b : Banco)
    (p : H11.Balance.paso (arista j).op a b) (r : Nat) (hr : 40≤r) : b r=a r := by
  have h := List.all_eq_true.mp cotasTabla (arista j) (List.mem_map.mpr ⟨j,hj,rfl⟩)
  simp only [acotada,Bool.and_eq_true] at h
  have lim := h.2
  cases tag : (arista j).op with
  | salto => simp [tag,H11.Balance.paso] at p; rw [p]
  | cero i => simp [tag,H11.Balance.paso] at p; rw [p.2]
  | inc i =>
    simp [tag] at lim; simp [tag,H11.Balance.paso] at p
    rw [p]; simp [show r≠i by omega]
  | dec i =>
    simp [tag] at lim; simp [tag,H11.Balance.paso] at p
    rw [p.2]; simp [show r≠i by omega]

private theorem packCero (B n : Nat) (x : Nat → Nat) (h : ∀ i, i<n → x i=0) :
    pack B n x=0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [pack,h 0 (by omega),ih _ (fun i hi => h (i+1) (by omega))] 

theorem paqueteDeEjecucion (e p n : Nat) (f : Nat → Nat) (x : Nat → Banco)
    (miembro : ∀ i, i<n → f i ∈ ids)
    (ej : Ejecucion (fun i => arista (f i)) n 0 211 (inicial e p) x) :
    ∃ d M X V u, 315+e+p<2^(d+1) ∧ (∀ r, 40≤r → X r=0 ∧ V r=0 ∧ u r=0) ∧
      Paquete e p d n M X V u := by
  let d := 316+e+p+n
  let B := 2^(d+1)
  have largo : d<2^d := Nat.lt_two_pow_self
  have doble : 2^d < B := Nat.pow_lt_pow_right (by decide) (by omega)
  have ancho : 315+e+p<B := Nat.lt_trans (show 315+e+p < d by dsimp [d]; omega)
    (Nat.lt_trans largo doble)
  have ini (r : Nat) : inicial e p r ≤ e+p := by simp only [inicial]; split <;> (first | omega | split <;> omega)
  have estim (i r : Nat) : i≤n → x i r≤e+p+i := by
    induction i with
    | zero => rw [ej.2.1]; exact fun _ => ini r
    | succ i ih =>
      intro h
      have := crece _ _ _ (ej.2.2 i (by omega)) r
      specialize ih (by omega); omega
  have alto (i r : Nat) (hi : i≤n) : x i r<2^d := by
    exact Nat.lt_of_le_of_lt (estim i r hi) (Nat.lt_trans (by dsimp [d]; omega : e+p+i<d) largo)
  have cero (i r : Nat) (hr : 40≤r) : i≤n → x i r=0 := by
    induction i with
    | zero => rw [ej.2.1]; simp [inicial,show r≠0 by omega,show r≠1 by omega]
    | succ i ih =>
      intro hi
      exact (conserva _ (miembro i (by omega)) _ _ (ej.2.2 i (by omega)) r hr).trans (ih (by omega))
  let M := marca B n f
  let X := fun r => pack B (n+1) (fun i => x i r)
  let V := fun r => pack B n (fun i => x i r)
  let u := x n
  have bp : 0<B := Nat.two_pow_pos _
  have xr (r i : Nat) (hi : i<n+1) : x i r<B := Nat.lt_trans (alto i r (by omega)) doble
  have xran (r : Nat) : X r<B^(n+1) := H11.REGDigitos.rangoPack B _ _ bp (xr r)
  have vran (r : Nat) : V r<B^n := H11.REGDigitos.rangoPack B _ _ bp (fun i hi => xr r _ (by omega))
  have cifras (r i : Nat) (hi : i<n+1) : digito B (X r) i=x i r :=
    H11.REGDigitos.cifraPack B (n+1) _ bp (xr r) i hi
  have iniB (r : Nat) : inicial e p r<B := by have := ini r; omega
  have cut (r : Nat) : X r = V r+B^n*u r := by
    rw [←H11.Balance.anexa B n (u r) (fun i => x i r)]
    apply H11.Balance.extPack
    intro i _
    by_cases h : i=n <;> simp [ultimo,h,u]
  have high (r : Nat) : X r &&& (2^d*H11.Bloques.geometrica B (n+1))=0 := by
    apply (H11.REGDigitos.guardaAlta d (n+1) (X r) (xran r)).mpr
    intro i hi; rw [cifras _ _ hi]; exact alto _ _ (by omega)
  obtain ⟨m,hf⟩ := fabricaMascaras d n f (by omega) miembro
  obtain ⟨g,hg,car⟩ := H11.REGSublistas.caminoEntero d n 0 211 ids M arista 0 X V u
    (inicial e p) m iniB xran vran cut high
  have eqf (i : Nat) (hi : i<n) : g i=f i := by
    have eq := (hg i hi).symm.trans (hf i hi)
    simpa using eq
  refine ⟨d,M,X,V,u,ancho,?_,m,iniB,xran,vran,cut,high,car.mpr ?_⟩
  · intro r hr
    exact ⟨packCero _ _ _ (fun i hi => cero i r hr (by omega)),packCero _ _ _
      (fun i hi => cero i r hr (by omega)),cero n r hr (by omega)⟩
  · exact transporta eqf (fun i hi => funext (fun r => cifras r i (by omega))) ej

theorem paqueteDeTrayectoria (e p : Nat) (h : ∃ b, Llega ⟨0,inicial e p⟩ ⟨211,b⟩) :
    ∃ d n M X V u, 315+e+p<2^(d+1) ∧ (∀ r, 40≤r → X r=0 ∧ V r=0 ∧ u r=0) ∧
      Paquete e p d n M X V u := by
  obtain ⟨b,h⟩ := h
  obtain ⟨n,s,a,z,c⟩ := cadenaDeLlega h
  obtain ⟨f,m,ej⟩ := ejecucionDeCadena s n (by rw [a]; exact Nat.zero_lt_succ _) c
  have pc0 := congrArg Estado.pc a
  have pcn := congrArg Estado.pc z
  have x0 := congrArg Estado.reg a
  rw [pc0,pcn,x0] at ej
  obtain ⟨d,M,X,V,u,rest⟩ := paqueteDeEjecucion e p n f (fun i => (s i).reg) m ej
  exact ⟨d,n,M,X,V,u,rest⟩

theorem paquetesIff (e p : Nat) :
    (∃ b, Llega ⟨0,inicial e p⟩ ⟨211,b⟩) ↔
      ∃ d n M X V u, 315+e+p<2^(d+1) ∧ (∀ r, 40≤r → X r=0 ∧ V r=0 ∧ u r=0) ∧
        Paquete e p d n M X V u := by
  refine ⟨paqueteDeTrayectoria e p,?_⟩
  rintro ⟨_,_,_,_,_,_,_,_,paquete⟩
  exact trayectoriaDePaquete paquete

#print axioms fabricaMascaras
#print axioms paqueteDeTrayectoria
#print axioms paquetesIff
end H12.Aristas
