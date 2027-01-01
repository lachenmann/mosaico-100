import Cifras22
namespace E22.Selector
open E22.Cifras E17.Fichas Mosaico96.Enlace
variable {A Q : Type} {T : Tabla A Q}

/-- Parámetros y decodificación de UNA cifra. No se toman como hipótesis propiedades de recorridos. -/
structure Codigo (A Q : Type) where
  K : Nat
  U : Nat
  E : Nat
  S : Nat
  theta : Nat
  valida : Nat → Prop
  o : Nat → H Q
  e : Nat → H Q
  n : Nat → V A
  s : Nat → V A

variable (c : Codigo A Q)
def localiza (u v z : Nat) := u*c.U + v*c.E + z*c.S

structure Fiel (T : Tabla A Q) : Prop where
  umbral : 16 ≤ c.theta
  pequena : c.K ≤ c.theta
  impar : c.K%2=1
  vacia : c.valida 0
  o0 : c.o 0 = .cero
  e0 : c.e 0 = .cero
  n0 : c.n 0 = .cero
  s0 : c.s 0 = .cero
  sub : ∀ {u}, c.valida u → parte c.K u
  propia : ∀ {u}, c.valida u → u<c.K
  nula : ∀ {u}, c.valida u → c.n u=.cero → c.s u=.cero → u=0
  semilla : ∀ {u b}, c.valida u → c.s u=.semilla b → c.K-u=if b then 2 else 4
  regla : ∀ {u}, c.valida u → Regla T (c.o u) (c.n u) (c.e u) (c.s u)
  existe : ∀ {o n e s}, Regla T o n e s → ∃ u, c.valida u ∧ c.o u=o ∧ c.n u=n ∧ c.e u=e ∧ c.s u=s

structure Prueba (R : Nat) : Prop where
  cabe : ∀ {u v z}, parte c.K u → c.valida v → c.valida z → localiza c u v z < R
  reconoce : ∀ {u v z}, parte c.K u → c.valida v → c.valida z →
    ((localiza c u v z &&& (R-c.theta))=0 ↔ c.valida u ∧ c.o u=c.e v ∧ c.n u=c.s z)

def total (R v : Nat) (us zs : List Nat) :=
  suma R us*c.U + (v+R*suma R us)*c.E + suma R zs*c.S
def mascara (R v : Nat) (us zs : List Nat) :=
  (total c R v us zs &&& ((R-c.theta)*unos R (us.length+1)))=0

inductive Curso : H Q → List (V A) → List Nat → Prop where
  | fin {xs} : Curso .cero (.cero::xs) []
  | mas {u us xs} : c.valida u → Curso (c.e u) xs us → Curso (c.o u) (c.n u::xs) (u::us)

variable {c} {R r u v z : Nat} {us zs : List Nat} {h : H Q} {xs ys : List (V A)}

theorem desarma (f : Fiel c T) (p : Curso c h xs us) :
    lista c.K us ∧ Linea T us.length h xs (us.map c.s) := by
  induction p with
  | fin => exact ⟨by simp [lista],.fin⟩
  | mas a _ ih => exact ⟨cabeza.mpr ⟨f.sub a,ih.1⟩,.mas (f.regla a) ih.2⟩

theorem arma (f : Fiel c T) {m : Nat} (p : Linea T m h xs ys) :
    ∃ us, us.map c.s=ys ∧ Curso c h xs us := by
  induction p with
  | fin => exact ⟨[],rfl,.fin⟩
  | mas a _ ih =>
    obtain ⟨u,b,rfl,rfl,rfl,rfl⟩ := f.existe a
    obtain ⟨us,rfl,h⟩ := ih
    exact ⟨u::us,rfl,.mas b h⟩

private theorem despliegue {R m a b : Nat} (hr : R=2^r) (g : c.theta<R)
    (f : Fiel c T) (ha : a<R) :
    ((a+R*b) &&& ((R-c.theta)*unos R (m+1)))=0 ↔
      (a &&& (R-c.theta))=0 ∧ (b &&& ((R-c.theta)*unos R m))=0 := by
  have ht := f.umbral
  rw [unos,Nat.mul_add _ 1,Nat.mul_one,Nat.mul_left_comm (R-c.theta) R]
  exact separa2 hr ha (by omega)

theorem paso (hr : R=2^r) (g : c.theta<R) (f : Fiel c T) (p : Prueba c R)
    (hu : parte c.K u) (hv : c.valida v) (hz : c.valida z) :
    mascara c R v (u::us) (z::zs) ↔
    (c.valida u ∧ c.o u=c.e v ∧ c.n u=c.s z) ∧ mascara c R u us zs := by
  have eq : total c R v (u::us) (z::zs) = localiza c u v z + R*total c R u us zs := by
    simp only [total,suma,localiza,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    ac_rfl
  unfold mascara
  rw [eq,List.length_cons,despliegue hr g f (p.cabe hu hv hz),p.reconoce hu hv hz]

theorem borde (hr : R=2^r) (g : c.theta<R) (f : Fiel c T) (p : Prueba c R)
    (hv : c.valida v) (hz : c.valida z) :
    mascara c R v [] (z::zs) ↔ .cero=c.e v ∧ .cero=c.s z := by
  have eq : total c R v [] (z::zs) = localiza c 0 v z + R*(suma R zs*c.S) := by
    simp [total,suma,localiza,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
  unfold mascara
  rw [eq,List.length_nil,despliegue hr g f (p.cabe cero hv hz),p.reconoce cero hv hz]
  simp [unos,f.vacia,f.o0,f.n0]

theorem finIff {x : V A} : Curso c h (x::xs) [] ↔ .cero=h ∧ .cero=x := by
  constructor
  · intro a;cases a;exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩;exact .fin

theorem masIff {x : V A} : Curso c h (x::xs) (u::us) ↔
    (c.valida u ∧ c.o u=h ∧ c.n u=x) ∧ Curso c (c.e u) xs us := by
  constructor
  · intro a;cases a with | mas a b => exact ⟨⟨a,rfl,rfl⟩,b⟩
  · rintro ⟨⟨a,rfl,rfl⟩,b⟩;exact .mas a b

theorem corre (hr : R=2^r) (g : c.theta<R) (f : Fiel c T) (p : Prueba c R)
    (h : lista c.K us) (hv : c.valida v) (hne : zs≠[]) (hz : ∀ i∈zs, c.valida i) :
    mascara c R v us (zs++us) ↔ Curso c (c.e v) ((zs++us).map c.s) us := by
  induction us generalizing v zs with
  | nil =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      rw [List.append_nil,List.map_cons,borde hr g f p hv (hz z (by simp))]
      exact finIff.symm
  | cons u us ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hu,hs⟩ := cabeza.mp h
      obtain ⟨hz,hw⟩ := List.forall_mem_cons.mp hz
      rw [List.cons_append,List.map_cons,paso hr g f p hu hv hz]
      have aux (a : c.valida u) :
          mascara c R u us (zs++u::us) ↔ Curso c (c.e u) ((zs++u::us).map c.s) us := by
        simpa [List.append_assoc] using ih hs a (zs:=zs++[u]) (by simp)
          (List.forall_mem_append.mpr ⟨hw,by simpa using a⟩)
      rw [masIff]
      exact and_congr_right (fun e => aux e.1)

def Acepta (c : Codigo A Q) (R w N X : Nat) :=
  (X*(c.U+R*c.E+R^w*c.S) &&& ((R-c.theta)*(unos R N+R^N)))=0

theorem unos_mas (R n : Nat) : unos R (n+1) = unos R n + R^n := by
  induction n with
  | zero => simp [unos]
  | succ n ih =>
    change 1+R*unos R (n+1)=1+R*unos R n+R^(n+1)
    rw [ih,Nat.mul_add,Nat.pow_succ',Nat.add_assoc]

theorem raster (hr : R=2^r) (g : c.theta<R) (f : Fiel c T) (p : Prueba c R)
    (h : lista c.K us) {w} (hw : 0<w) :
    Acepta c R w us.length (suma R us) ↔
    Curso c .cero (List.replicate w .cero ++ us.map c.s) us := by
  have e := corre hr g f p h f.vacia (zs:=List.replicate w 0)
    (by simpa using (Nat.ne_of_gt hw)) (by intro i hi;rw [(List.mem_replicate.mp hi).2];exact f.vacia)
  have t : total c R 0 us (List.replicate w 0 ++ us)=suma R us*(c.U+R*c.E+R^w*c.S) := by
    rw [total,desplaza,Nat.zero_add,Nat.mul_add,Nat.mul_add]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [mascara,t,unos_mas,List.map_append,List.map_replicate,f.s0,f.e0] at e
  exact e

#print axioms desarma
#print axioms arma
#print axioms paso
#print axioms borde
#print axioms corre
#print axioms raster
end E22.Selector
