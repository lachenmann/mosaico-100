import AristasBordes
import PrefijoBase

namespace H12.Aristas
open H12.Prefijo (V Perfil total m x b entrada fprohib)
open H11.Bloques (geometrica)
open H11.REGSublistas (subsuma ramaCero)
open H11.Balance (aumentar disminuir)
open H11.Trayectoria (bit)

private theorem bajoSuma (M : Nat → Nat) (xs : List Nat) (j : Nat) (hj : j∈xs) :
    M j ≤ (xs.map M).sum := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    rcases List.mem_cons.mp hj with h|h
    · subst a; simp
    · have := ih h; simp; omega

noncomputable def leeM (σ : String → Int) (j : Nat) := (m σ j).toNat
noncomputable def leeX (σ : String → Int) (k r : Nat) :=
  if r<40 then (x σ r k).toNat else 0

theorem paqueteLeido (e p d n : Nat) (σ : String → Int) (pr : Perfil σ)
    (pos : ∀ i, 2≤i → i<523 → 0<V σ i)
    (ie : V σ 0=e) (ip : V σ 1=p)
    (hb : b σ=(2^(d+1):Nat)) (hN : V σ 3=((2^(d+1))^(n+1):Nat))
    (hT : V σ 4=((2^(d+1))^n:Nat))
    (ar : ∀ j<315, (m σ j).toNat &&& (fprohib σ).toNat = 0)
    (al : ∀ r<40, (x σ r 0).toNat &&& (V σ 2*V σ 5).toNat=0)
    (ze : ∀ r<40, (x σ r 0).toNat &&& ((b σ-1)*total σ (Prefijo.ceros r)).toNat=0) :
    Paquete e p d n (leeM σ) (leeX σ 0) (leeX σ 1) (leeX σ 2) := by
  let B := 2^(d+1)
  let M := leeM σ
  let Y := leeX σ
  have bp : 0<B := Nat.two_pow_pos _
  have bt : 1<B := Nat.one_lt_two_pow (by omega)
  have base : b σ=(B:Int) := hb
  have tam : V σ 3=(B^(n+1):Nat) := hN
  have pen : V σ 4=(B^n:Nat) := hT
  have uno : 0 < (B^n:Nat) := Nat.pow_pos bp
  have npos : 0 < (B^(n+1):Nat) := Nat.pow_pos bp
  have ancho : 315+e+p<B := by
    have h := pr.ancho; rw [base,ie,ip] at h
    have := pos 6 (by decide) (by decide); omega
  have half : V σ 2=(2^d:Nat) := by
    have natB : B=(2^d:Nat)*2 := Nat.pow_succ ..
    have h : 2*V σ 2=(((2^d:Nat):Int)*2) := by
      change b σ=_
      rw [base,natB,Int.natCast_mul]
      rfl
    omega
  have castSub : ((B-1:Nat):Int)=(B:Int)-1 := by omega
  have rect : (B-1)*(V σ 5).toNat=B^(n+1)-1 := by
    have h := pr.rectangulo
    have rv := Int.toNat_of_nonneg (Int.le_of_lt (pos 5 (by decide) (by decide)))
    rw [base,tam,Int.mul_comm] at h
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,castSub,rv,h]
    omega
  have R : V σ 5=(geometrica B (n+1):Int) := by
    have hr := H11.Bloques.bandaUnica B (n+1) _ bt rect
    have rn := Int.toNat_of_nonneg (Int.le_of_lt (pos 5 (by decide) (by decide)))
    rw [hr] at rn; exact rn.symm
  have K : V σ 5-V σ 4=(geometrica B n:Int) := by
    rw [R,pen,H11.REGDigitos.franja,Int.natCast_add]; omega
  have cm (j : Nat) (hj : j∈ids) : (M j:Int)=m σ j := by
    have lim := List.mem_range.mp hj
    have z := pos (7+j) (by omega) (by omega)
    exact Int.toNat_of_nonneg (show 0≤V σ (7+j)-1 by omega)
  have cy (r k : Nat) (hr : r<40) (hk : k≤2) : (Y k r:Int)=x σ r k := by
    have z := pos (322+5*r+k) (by omega) (by omega)
    simp only [Y,leeX,ite_eq_left hr]
    exact Int.toNat_of_nonneg (show 0≤V σ (322+5*r+k)-1 by omega)
  have csum (js : List Nat) (h : ∀ j∈js, j∈ids) : (((js.map M).sum:Nat):Int)=total σ js := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      simp only [total,List.map_cons,List.sum_cons,Int.natCast_add]
      rw [cm j (h j (by simp)),ih (fun a ha => h a (by simp [ha]))]
      rfl
  have csub (f : Nat → Bool) : ((subsuma ids M f):Int)=total σ (ids.filter f) :=
    csum _ (fun _ hj => (List.mem_filter.mp hj).1)
  have part : (ids.map M).sum=geometrica B n := by
    apply Int.ofNat_inj.mp
    rw [csum ids (fun _ h => h),pr.particion,K]
  have kg : geometrica B n<B^(n+1) := by
    have h := H11.REGDigitos.rangoPack B n (fun _ => 1) bp (fun _ _ => bt)
    rw [H11.REGDigitos.unidades] at h
    exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right bp (by omega))
  have forbid : (fprohib σ).toNat=B^(n+1)-1-geometrica B n := by
    unfold fprohib; rw [K,tam]; omega
  have maskRange (j : Nat) (hj : j∈ids) : M j<B^(n+1) := by
    have h := bajoSuma M ids j hj; rw [part] at h; omega
  have imp (j : Nat) (hj : j∈ids) : M j &&& geometrica B n = M j := by
    have erased := ar j (List.mem_range.mp hj)
    rw [forbid] at erased
    have h := H11.Guardas.complemento ((d+1)*(n+1)) (M j) (geometrica B n)
      (by simpa [Nat.pow_mul,B] using maskRange j hj) (by simpa [Nat.pow_mul,B] using kg)
    rw [Nat.pow_mul] at h
    exact h.mp erased
  have subH : ((2^d * geometrica B (n+1):Nat):Int)=V σ 2 * V σ 5 := by
    rw [half,R,Int.natCast_mul]
  have posX (r : Nat) (hr : r<40) : Y 0 r<B^(n+1) := by
    have h := pr.cotaX r hr; rw [tam,←cy r 0 hr (by decide)] at h
    have := pos (322+5*r+4) (by omega) (by omega); omega
  have posV (r : Nat) (hr : r<40) : Y 1 r<B^n := by
    have h := pr.cotaV r hr; rw [pen,←cy r 1 hr (by decide)] at h
    have := pos (322+5*r+3) (by omega) (by omega); omega
  have hiB (r : Nat) : inicial e p r<B := by
    simp only [inicial]; split <;> (first | omega | split <;> omega)
  have ce (r : Nat) : (inicial e p r:Int)=entrada σ r := by
    by_cases a : r=0 <;> by_cases c : r=1 <;> simp [inicial,entrada,a,c,ie,ip]
  have rest (r : Nat) (hr : 40≤r) (k : Nat) : Y k r=0 := by simp [Y,leeX,show ¬r<40 by omega]
  refine ⟨⟨bt,by simpa [ids] using (show 315<B by omega),maskRange,imp,part⟩,hiB,?_,?_,?_,?_,?_⟩
  · intro r; by_cases hr : r<40
    · exact posX r hr
    · change Y 0 r<_; rw [rest r (by omega)]; exact npos
  · intro r; by_cases hr : r<40
    · exact posV r hr
    · change Y 1 r<_; rw [rest r (by omega)]; exact uno
  · intro r; by_cases hr : r<40
    · change Y 0 r=Y 1 r+B^n*Y 2 r
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,cy r 0 hr (by decide),cy r 1 hr (by decide),
        cy r 2 hr (by decide),←pen]
      exact pr.corte r hr
    · change Y 0 r=Y 1 r+B^n*Y 2 r
      simp [rest r (by omega)]
  · intro r; by_cases hr : r<40
    · have h := al r hr; rw [←subH,Int.toNat_natCast] at h
      simpa only [leeX,ite_eq_left hr] using h
    · change Y 0 r &&& _ = _; rw [rest r (by omega)]; simp
  · apply (balancesFinitosIff e p B n M (Y 0) (Y 1) (fun r h => ⟨rest r h 0,rest r h 1⟩)).mp
    refine ⟨?_,?_,?_⟩
    · intro l hl
      have h := pr.etiquetas l hl
      have sale : ((B^n:Nat):Int)*(bit 211 l:Int)=(if l=211 then V σ 4 else 0) := by
        by_cases a : l=211
        · subst l; simp [bit,pen]
        · simp [bit,a,Ne.symm a]
      have comienzo : (bit 0 l:Int)=(if l=0 then 1 else 0) := by
        by_cases a : l=0
        · subst l; rfl
        · simp [bit,a,Ne.symm a]
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,csub,sale,comienzo,←base]
      simpa only [Prefijo.desde,Prefijo.hacia,Bool.beq_eq_decide_eq,Int.add_comm] using h
    · intro r hr
      have h := pr.actualiza r hr
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,csub,←base,ce,cy r 0 hr (by decide),cy r 1 hr (by decide)]
      simpa only [Prefijo.incrementos,Prefijo.decrementos,Bool.beq_eq_decide_eq] using h
    · intro r hr
      have h := ze r hr
      have cz : (((B-1)*subsuma ids M (fun j => ramaCero (arista j).op r):Nat):Int) =
          (b σ-1)*total σ (Prefijo.ceros r) := by rw [Int.natCast_mul,castSub,csub,base]; rfl
      rw [←cz,Int.toNat_natCast] at h
      simpa only [Y,leeX,ite_eq_left hr] using h

#print axioms paqueteLeido
end H12.Aristas
