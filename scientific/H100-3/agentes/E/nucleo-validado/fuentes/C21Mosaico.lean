import C21Bordes

namespace H21.Producto
open H11.Balance H11.REGDigitos H11.Bloques H2.FichasE
set_option maxHeartbeats 2000000

def constante (D q R b M : Nat) (tab : Nat → Ficha) :=
  col D q (q-1) (fun _ => 1)+col D q (3*q-1) (caraO M tab)+
    col D q (5*q-1) (caraN M tab)+R*col D q (3*q-1) (caraE tab)+
    R^b*col D q (5*q-1) (caraS tab)

def observador (D q R b h : Nat) :=
  tres D q (D-1) (D-1) (D-1)*geometrica R (b*h+b)
def blanco (D q R b h M : Nat) := tres D q 1 M M*geometrica R (b*h)
def admitidas (D q R b h : Nat) (tab : Nat → Ficha) :=
  permiso D q R (b*h) (autorizacion b tab)
def salida (D q R b M X : Nat) (tab : Nat → Ficha) (top : Nat → Nat) :=
  X*constante D q R b M tab+D^(5*q-1)*pack R b top

def Pruebas (D q R b h M X : Nat) (tab : Nat → Ficha) (top : Nat → Nat) : Prop :=
  0<X ∧ X &&& admitidas D q R b h tab=X ∧
    salida D q R b M X tab top &&& observador D q R b h=blanco D q R b h M

theorem mascaraFisica (D q R b h : Nat) (hb : 0<b) (tab : Nat → Ficha) :
    let Kp := mascara D q (fun j => decide ((tab j).oeste≠0))
    let K0 := mascara D q (fun j => decide ((tab j).oeste=0))
    (admitidas D q R b h tab : Int) =
      (Kp : Int)*geometrica R (b*h)-((Kp : Int)-K0)*geometrica (R^b) h := by
  let p := fun j => decide ((tab j).oeste≠0)
  let z := fun j => decide ((tab j).oeste=0)
  have aa : autorizacion b tab = fun i => if i%b=0 then z else p := by
    funext i j
    by_cases c : i%b=0 <;> simp [autorizacion,c,p,z]
  unfold admitidas
  rw [aa]
  exact permisoFisico R D b h q hb z p

theorem limitePermiso (d r q b h : Nat) (tab : Nat → Ficha) (hd : 1<2^d)
    (hr : (2^d)^q≤2^r) : admitidas (2^d) q (2^r) b h tab<(2^r)^(b*h) :=
  rangoPack _ _ _ (Nat.two_pow_pos _) (fun _ _ => Nat.lt_of_lt_of_le (mascaraMenor _ _ hd _) hr)

theorem tiposUnicos (q j : Nat) (hj : j<q) : tipos q (fun k => decide (k=j))=[j] := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases last : j=q
    · subst j
      have nil : (List.range q).filter (fun k => decide (k=q))=[] :=
        List.filter_eq_nil_iff.mpr (fun k hk => by have := List.mem_range.mp hk; simp; omega)
      simp [tipos,List.range_succ,nil]
    · have hh := ih (by omega)
      simpa [tipos,List.range_succ,Ne.symm last] using hh

theorem tablero_iff (d r q b h M : Nat) (hb : 0<b) (hh : 0<h)
    (tab : Nat → Ficha) (top : Nat → Nat) (H : Colores q M tab)
    (ht : ∀ i<b, top i≤M) (hd : 5*(q*M)+M<2^d) (hr : (2^d)^(6*q)≤2^r) :
    (∃ X, Pruebas (2^d) q (2^r) b h M X tab top) ↔
      ∃ j, Tablero q b h tab top j := by
  let D := 2^d
  let R := 2^r
  let N := b*h
  have hq := H.positivos.1
  have hm := H.positivos.2
  have h1 : 1<D := by omega
  have hD := Nat.two_pow_pos d
  have sm : D^q≤R := Nat.le_trans (Nat.pow_le_pow_right hD (by omega : q≤6*q)) hr
  have obs (sel : Nat → List Nat) (hs : ∀ i<N, Indices q (sel i)) :=
    observaProducto d r q M N b hb (caraO M tab) (caraE tab) (caraN M tab) (caraS tab)
        sel top (colorLimites H) hs ht hd hr
  constructor
  · rintro ⟨X,hx,sub,y⟩
    obtain ⟨g,allow,he⟩ := (seleccionGlobal r d q N X h1 sm (autorizacion b tab)).mp sub
    rw [he] at y
    have checks := (obs (fun i => tipos q (g i)) (fun i _ => indTipos _ _)).mp y
    obtain ⟨j,board,_⟩ := decideUna hb hh H g allow checks
    exact ⟨j,board⟩
  · rintro ⟨j,board⟩
    let g := fun i k => decide (k=j i)
    let sel := fun i => [j i]
    let X := pack R N (fun i => eleccion D (sel i))
    have hN : 0<N := Nat.mul_pos hb hh
    have he : X=permiso D q R N g := by
      apply extPack
      intro i hi
      dsimp only [mascara,g]
      rw [tiposUnicos _ _ (board.indice i hi)]
    have pos : 0<X := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
      change 0<pack R N _
      rw [hk,pack]
      have ep : 0<eleccion D (sel 0) := by simpa [eleccion,sel] using Nat.pow_pos (n:=j 0) hD
      omega
    have allow (i : Nat) (hi : i<N) (k : Nat) (_hk : k<q) (hk' : g i k=true) :
        autorizacion b tab i k=true := by
      obtain rfl : k=j i := of_decide_eq_true hk'
      exact decide_eq_true (board.comienzo i hi)
    have hs (i : Nat) (hi : i<N) : Indices q (sel i) := by
      exact ⟨by simpa [sel] using board.indice i hi,by simp [sel]; omega⟩
    exact ⟨X,pos,(seleccionGlobal r d q N X h1 sm _).mpr ⟨g,allow,he⟩,
      (obs sel hs).mpr (objetivosTablero hb hh H board)⟩

theorem geometricaSuma (R N b : Nat) :
    geometrica R (N+b)=geometrica R N+R^N*geometrica R b := by
  simpa [unidades] using packConcat R N b (fun _ => 1)

theorem observadorCubre (D q R b h : Nat) (hD : 1<D) (hR : 0<R) (hb : 0<b) :
    R^(b*h)≤observador D q R b h := by
  have gt : 0<geometrica R b := Nat.lt_of_lt_of_le hb (filas R b hR)
  have kt : 0<tres D q (D-1) (D-1) (D-1) := by
    have a : 0<(D-1)*D^(q-1) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    unfold tres; omega
  have a := Nat.le_mul_of_pos_right (R^(b*h)) gt
  have k := Nat.le_mul_of_pos_left (geometrica R (b*h+b)) kt
  rw [geometricaSuma] at k
  unfold observador
  rw [geometricaSuma]
  omega

theorem blancoIncluido (d r q b h M : Nat) (hq : 0<q) (hd : 1<2^d) (hm : M<2^d)
    (hr : (2^d)^(6*q)≤2^r) :
    blanco (2^d) q (2^r) b h M &&& observador (2^d) q (2^r) b h=
      blanco (2^d) q (2^r) b h M := by
  let D := 2^d
  let R := 2^r
  let N := b*h
  let kt := tres D q 1 M M
  let ko := tres D q (D-1) (D-1) (D-1)
  have hD := Nat.two_pow_pos d
  have hR := Nat.two_pow_pos r
  have hd' : D-1<D := by omega
  have lo : kt<D^(6*q) := tresMenor D q 1 M M hq hd hm hm
  have ht : kt<R := Nat.lt_of_lt_of_le lo hr
  have ho : ko<R := Nat.lt_of_lt_of_le (tresMenor D q _ _ _ hq hd' hd' hd') hr
  have t1 : q-1≠3*q-1 := by omega
  have t2 : q-1≠5*q-1 := by omega
  have t3 : 3*q-1≠5*q-1 := by omega
  have cif (i : Nat) (hi : i<6*q) : digito D kt i=perfil q 1 M M i := by
    change digito D (tres D q 1 M M) i=_
    rw [←seriePerfil _ _ _ _ _ hq]
    exact cifraPack _ _ _ hD (fun k _ => limitePerfil _ _ _ _ _ hq hd hm hm k) _ hi
  have ksub : kt &&& ko=kt := (miraTres d q kt 1 M M hq hd hm hm lo).mpr
    ⟨by simpa [perfil,t1,t2] using cif (q-1) (by omega),
     by simpa [perfil,t1.symm,t3] using cif (3*q-1) (by omega),
     by simpa [perfil,t2.symm,t3.symm] using cif (5*q-1) (by omega)⟩
  let t := ventana 0 N (fun _ => kt)
  have ht' (i : Nat) : t i<R := by
    dsimp [t,ventana]; split <;> omega
  have ec (n k : Nat) : pack R n (fun _ => k)=k*geometrica R n := by
    simpa [unidades] using packEscalar R n k (fun _ => 1)
  have et : pack R (N+b) t=kt*geometrica R N := by
    simpa [t,ec] using empaquetaVentana R 0 N (N+b) (fun _ => kt) (by omega)
  change (kt*geometrica R N) &&& (ko*geometrica R (N+b))=kt*geometrica R N
  rw [←et,←ec, andEmpaqueta _ _ _ _ _ (fun _ _ => ho) (fun i _ => ht' i)
    (rangoPack _ _ _ hR (fun i _ => ht' i))]
  intro i hi
  rw [cifraPack _ _ _ hR (fun i _ => ht' i) i hi]
  by_cases in_ : i<N <;> simp [t,ventana,in_,ksub]

theorem incluido_iff (X U : Nat) : X &&& U=X ↔ H2.A2.Incl X U := by
  constructor
  · intro eq i hi
    have bit := congrArg (fun n : Nat => n.testBit i) eq
    simpa [Nat.testBit_and,hi] using bit
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro i
    cases h : X.testBit i with
    | false => simp [Nat.testBit_and,h]
    | true => simp [Nat.testBit_and,h,sub i h]

theorem campoFisico (Y H T : Nat) (in_ : T &&& H=T) :
    Y &&& H=T ↔ T≤Y ∧ (Y-T) &&& H=0 := by
  rw [H2.A2.mascaraExacta Y H T ((incluido_iff _ _).mp in_)]
  constructor
  · rintro ⟨a,rfl,sub⟩
    exact ⟨by omega,by simpa using (H100.EXP01.mascara a H).mp ((H2.A2.inclSinAcarreo _ _).mp sub)⟩
  · rintro ⟨hle,dis⟩
    exact ⟨Y-T,by omega,(H2.A2.inclSinAcarreo _ _).mpr ((H100.EXP01.mascara _ _).mpr dis)⟩

theorem permisoDisjunto (X U : Nat) : X &&& U=X ↔ X≤U ∧ X &&& (U-X)=0 := by
  constructor
  · intro h
    have le : X≤U := h ▸ (show X &&& U≤U from Nat.and_le_right)
    have sub := (incluido_iff _ _).1 h
    have su : X+(U-X)=U := by omega
    have p : H2.A2.Incl X (X+(U-X)) := by rw [su]; exact sub
    exact ⟨le,(H100.EXP01.mascara _ _).1 ((H2.A2.inclSinAcarreo _ _).1 p)⟩
  · rintro ⟨le,dis⟩
    have sub := (H2.A2.inclSinAcarreo _ _).2 ((H100.EXP01.mascara _ _).2 dis)
    exact (incluido_iff _ _).2 (by simpa [Nat.add_sub_of_le le] using sub)

#print axioms blancoIncluido
#print axioms campoFisico
#print axioms tablero_iff
end H21.Producto
