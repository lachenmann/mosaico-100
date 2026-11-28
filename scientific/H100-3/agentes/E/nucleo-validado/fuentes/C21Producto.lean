import A2Campos
import A2Bits
import H2Banco40

namespace H21.Producto
open H11.Balance H11.REGDigitos H2.Campos
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

/-- Una ventana finita en una función de posiciones. -/
def ventana [Inhabited α] (a n : Nat) (f : Nat → α) (i : Nat) : α :=
  if a≤i ∧ i<a+n then f (i-a) else default

theorem packNulo (R t : Nat) : pack R t (fun _ => 0)=0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [pack,ih]

theorem empaquetaVentana (R a n t : Nat) (f : Nat → Nat) (ht : a+n≤t) :
    pack R t (ventana a n f)=R^a*pack R n f := by
  induction a generalizing n t f with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    induction n generalizing t f with
    | zero =>
      have hz : ventana 0 0 f=(fun _ => 0) := by funext i; simp [ventana]
      rw [hz,packNulo]; rfl
    | succ n ih =>
      cases t with
      | zero => omega
      | succ t =>
        change ventana 0 (n+1) f 0 + R*pack R t (fun i => ventana 0 (n+1) f (i+1)) = _
        have hs : (fun i => ventana 0 (n+1) f (i+1)) =
             ventana 0 n (fun i => f (i+1)) := by funext i; simp [ventana]
        rw [hs,ih _ _ (by omega)]
        simp [pack,ventana]
  | succ a ih =>
    cases t with
    | zero => omega
    | succ t =>
      change ventana (a+1) n f 0 + R*pack R t (fun i => ventana (a+1) n f (i+1)) = _
      have hs : (fun i => ventana (a+1) n f (i+1))=ventana a n f := by
        funext i
        unfold ventana
        simp only [Nat.add_le_add_iff_right,Nat.add_sub_add_right]
        by_cases hi : a≤i ∧ i<a+n
        · simp [hi,show i+1<a+1+n by omega]
        · simp [hi,show ¬(a≤i ∧ i+1<a+1+n) by omega]
      rw [hs,ih _ _ _ (by omega)]
      simp [ventana,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]

def eleccion (D : Nat) (xs : List Nat) := (xs.map (fun j => D^j)).sum

def col (D q k : Nat) (f : Nat → Nat) := valor D (fila q k 0 f)

def palabra (D q : Nat) (o e n s : Nat → Nat) (x y z : List Nat) (u : Nat) :=
  valor D (sitio q o e n s x y z u)

theorem evalSitio (D q : Nat) (o e n s : Nat → Nat) (x y z : List Nat) (u : Nat) :
    palabra D q o e n s x y z u =
    (col D q (q-1) (fun _ => 1)+col D q (3*q-1) o+col D q (5*q-1) n)*eleccion D x+
    col D q (3*q-1) e*eleccion D y+
    col D q (5*q-1) s*eleccion D z+D^(5*q-1)*u := by
  have app (a b : List Monomio) : valor D (a++b)=valor D a+valor D b := by simp [valor]
  simp only [palabra,sitio,app,tablaEsProducto]
  simp only [col,eleccion,Nat.add_mul,valor,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  ac_rfl

def montada (D q N b : Nat) (o e n s : Nat → Nat) (sel : Nat → List Nat)
    (top : Nat → Nat) (i : Nat) :=
  palabra D q o e n s (ventana 0 N sel i) (ventana 1 N sel i)
    (ventana b N sel i) (ventana 0 b top i)

theorem empaquetaProducto (D q R N b : Nat) (hb : 0<b) (o e n s : Nat → Nat)
    (sel : Nat → List Nat) (top : Nat → Nat) :
    pack R (N+b) (montada D q N b o e n s sel top) =
    (pack R N (fun i => eleccion D (sel i))) *
      (col D q (q-1) (fun _ => 1)+col D q (3*q-1) o+col D q (5*q-1) n+
       R*col D q (3*q-1) e+R^b*col D q (5*q-1) s)+
      D^(5*q-1)*pack R b top := by
  let c := col D q (q-1) (fun _ => 1)+col D q (3*q-1) o+col D q (5*q-1) n
  let ce := col D q (3*q-1) e
  let cs := col D q (5*q-1) s
  let f := fun i => eleccion D (sel i)
  have vent (a i : Nat) : eleccion D (ventana a N sel i)=ventana a N f i := by
    unfold ventana; split <;> rfl
  have he : montada D q N b o e n s sel top = fun i =>
      c*ventana 0 N f i + ce*ventana 1 N f i + cs*ventana b N f i +
      D^(5*q-1)*ventana 0 b top i := by
    funext i
    simp only [montada,evalSitio,vent,c,cs,ce]
  rw [he]
  simp only [suma, packEscalar]
  rw [empaquetaVentana _ 0 N _ f (by omega),empaquetaVentana _ 1 N _ f (by omega),
      empaquetaVentana _ b N _ f (by omega),empaquetaVentana _ 0 b _ top (by omega)]
  simp only [Nat.one_mul,Nat.pow_zero,Nat.pow_one,c,ce,cs,f,Nat.mul_add,Nat.add_mul]
  ac_rfl

structure Limites (q M : Nat) (o e n s : Nat → Nat) : Prop where
  positivos : 0<q ∧ 0<M
  oeste : ∀ j<q, o j≤M
  este : ∀ j<q, e j≤M
  norte : ∀ j<q, n j≤M
  sur : ∀ j<q, s j≤M

structure Indices (q : Nat) (x : List Nat) : Prop where
  color : ∀ j∈x, j<q
  tam : x.length≤q

theorem camposSitio (D q M R : Nat) (o e n s : Nat → Nat)
    (x y z : List Nat) (u : Nat)
    (hl : Limites q M o e n s) (hx : Indices q x) (hy : Indices q y)
    (hz : Indices q z) (hu : u≤M)
    (hd : 5*(q*M)+M<D) (hr : D^(6*q)≤R) :
    let P := palabra D q o e n s x y z u
    P<R ∧ digito D P (q-1)=x.length ∧
    digito D P (3*q-1)=(x.map o).sum+(y.map e).sum ∧
    digito D P (5*q-1)=(x.map n).sum+(z.map s).sum+u := by
  have hq := hl.positivos.1
  have hm := hl.positivos.2
  let xs := sitio q o e n s x y z u
  have ra (j : Nat) (h : j<q) : j≤q-1 := by omega
  have rb (j : Nat) (h : j<q) : j≤3*q-1 := by omega
  have rc (j : Nat) (h : j<q) : j≤5*q-1 := by omega
  have bd (t : Nat) (f : Nat → Nat) (k : Nat) (a : List Nat) (ha : Indices q a)
      (rang : ∀ j<q,j≤t) (lim : ∀ j<q,f j≤M) :
      coef k (filas q t f a)≤q*M :=
    Nat.le_trans (cotaFilas q t k M f a rang lim) (Nat.mul_le_mul_right _ ha.tam)
  have grad (t : Nat) (f : Nat → Nat) (a : List Nat) (ha : Indices q a)
      (rang : ∀ j<q,j≤t) (ht : t≤5*q-1) (m : Monomio) (mem : m∈filas q t f a) :
      m.1<6*q := by have := gradoBanda _ _ _ _ rang ha.color _ mem; omega
  have grado (m : Monomio) (mem : m∈xs) : m.1<6*q := by
    simp only [xs,sitio,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with ((((a|a)|a)|a)|a)|rfl
    · exact grad _ _ _ hx ra (by omega) _ a
    · exact grad _ _ _ hx rb (by omega) _ a
    · exact grad _ _ _ hy rb (by omega) _ a
    · exact grad _ _ _ hx rc (by omega) _ a
    · exact grad _ _ _ hz rc (by omega) _ a
    · simp; omega
  have cap (k : Nat) (_hk : k<6*q) : coef k xs<D := by
    have a := bd _ (fun _ => 1) k x hx ra (fun _ _ => hm)
    have b := bd _ _ k x hx rb hl.oeste
    have c := bd _ _ k y hy rb hl.este
    have d := bd _ _ k x hx rc hl.norte
    have h := bd _ _ k z hz rc hl.sur
    have ap (v w : List Monomio) : coef k (v++w)=coef k v+coef k w := by simp [coef]
    simp only [xs,sitio,ap]
    have single : coef k [(5*q-1,u)] ≤ M := by simp [coef]; split <;> omega
    omega
  have lee (k : Nat) (hk : k<6*q) := leeCampo D (6*q) xs (by omega) grado cap k hk
  have c := centrosSitio q hq o e n s x y z u hx.color hy.color hz.color
  exact ⟨Nat.lt_of_lt_of_le (rangoPalabra _ _ xs (by omega) grado cap) hr,
    (lee _ (by omega)).trans c.1,(lee _ (by omega)).trans c.2.1,
    (lee _ (by omega)).trans c.2.2⟩

end H21.Producto
