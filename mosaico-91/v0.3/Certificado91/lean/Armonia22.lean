import Semilla22
namespace E22.Armonia
open E22.Cifras E22.Selector E22.Semilla E17.Fichas Mosaico96.Enlace
open E18.Puente E18.Cinta E21.Concreta E21.Borde H11.Fuente Etapa15
variable {R r w N X Y d : Nat}

def Transporte (R w N Y d : Nat) := ∃ t C Q gd gc : Nat,
  0<t ∧ 0<C ∧ 0<Q ∧ 0<gd ∧ 0<gc ∧ d+gd=R ∧ R*t=R^w ∧ C+gc=t ∧
  Y+d=R^w*Q+(R-2)*C ∧ (unos R N &&& C)=0

theorem proyeccion (R w N : Nat) (le : w≤N) : ∃ z, unos R N = unos R w + R^w*z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih (by omega)
    exact ⟨t+R^n,by rw [←Nat.add_assoc,unos_mas,h,Nat.pow_add,Nat.mul_add,Nat.add_assoc]⟩

theorem acorta (hr : R=2^r) (le : w≤N) {C : Nat} (hc : C<R^w) :
    (unos R N &&& C)=0 ↔ (unos R w &&& C)=0 := by
  have pw : R^w=2^(r*w) := by rw [hr,Nat.pow_mul]
  obtain ⟨z,hz⟩ := proyeccion R w N le
  rw [separa pw,hz,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,
    Nat.and_zero]
  conv => rhs;rw [separa pw,Nat.mod_eq_of_lt hc,Nat.div_eq_of_lt hc,Nat.and_zero]

theorem acopla (hr : R=2^r) (gt : 16<R) (hw : 0<w) (le : w≤N) :
    Transporte R w N Y d ↔ Mosaico96.Enlace92.cumple R (R^w) Y d := by
  have hm {t C gc : Nat} (a : 0<gc) (b : R*t=R^w) (l : C+gc=t) :
      (unos R N &&& C)=0 ↔ (unos R w &&& C)=0 := by
    have he := Nat.le_mul_of_pos_left t (show 0<R by omega)
    exact acorta hr le (by omega)
  have h5 : (R-1)*unos R w=R^w-1 := by
    have h := geometrica (R:=R) (by omega) w
    omega
  constructor
  · rintro ⟨t,C,Q,gd,gc,a,b,q,l,k,x,y,j,u,m⟩
    have hG : 0<unos R w := by cases w with
      | zero => contradiction
      | succ w => rw [unos];omega
    exact ⟨t,unos R w,C,Q,gd,gc,a,hG,b,q,l,k,x,y,h5,j,u,(hm k y j).mp m⟩
  · rintro ⟨t,G,C,Q,gd,gc,a,_,b,q,l,k,x,y,f,j,u,m⟩
    have eq := (dimensiones (by omega) hw rfl y f).2
    rw [eq] at m
    exact ⟨t,C,Q,gd,gc,a,b,q,l,k,x,y,j,u,(hm k y j).mpr m⟩

abbrev Clave := Codigo (C ST GT) (K ST)
def Alineado (c : Clave) (R d : Nat) :=
  ∃ w N X Y : Nat, 0<w ∧ w≤N ∧ 0<X ∧ 0<Y ∧
    X+Y=c.K*unos R N ∧ (X &&& Y)=0 ∧ Y%2=0 ∧
    Acepta c R w N X ∧ Transporte R w N Y d

variable {c : Clave} {i p : Nat}
theorem par (hr : R=2^r) (gt : 16<R) : R%2=0 := by
  cases r with
  | zero => simp at hr;omega
  | succ r => rw [hr,Nat.pow_succ,Nat.mul_mod_left]

theorem lectura (f : Fiel c (tabla M)) (hr : R=2^r) (g : c.theta<R) (pr : Prueba c R)
    (a : Alineado c R d) : ∃ Y bs, Verifica fichas d R Y bs := by
  obtain ⟨w,N,X,Y,hw,le,_,_,eq,dis,pa,mask,tr⟩ := a
  have gt := Nat.lt_of_le_of_lt f.umbral g
  obtain ⟨us,rfl,h,rfl,rfl⟩ := E22.Cifras.lee hr (Nat.lt_of_le_of_lt f.pequena g) eq dis
  have curso := (raster hr g f pr h hw).mp mask
  obtain ⟨bs,zs,ne,rfl,pl,ini⟩ := E22.Semilla.origen f (par hr gt) hw le pa curso
  have hv := E22.Semilla.valor f R curso ini
  refine ⟨_,bs,tejado.mpr ⟨ne,pl⟩,?_,(acopla hr gt hw le).mp tr⟩
  rw [hv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (resto gt bs)]

theorem escritura (f : Fiel c (tabla M)) (hr : R=2^r) (g : c.theta<R) (pr : Prueba c R)
    {bs : List Bool} (h : ∀ t : Nat, 0<t →
      CierrePlano M d R (semillas R (bs.map entero) + R^bs.length*t) bs) :
    Alineado c R d := by
  obtain ⟨ne,n,zs,a⟩ := (h 1 (by decide)).1
  rw [List.length_map] at a
  obtain ⟨us,ini,curso⟩ := arma f a
  rw [←ini] at curso
  have gt := Nat.lt_of_le_of_lt f.umbral g
  have hw : 0<bs.length := by cases bs <;> simp_all
  obtain ⟨le,hp⟩ := positivo f R ne curso ini
  have hv := E22.Semilla.valor f R curso ini
  have tr := (h _ hp).2.2
  rw [←hv] at tr
  obtain ⟨pa,pb⟩ := paridad f (par hr gt) ne curso ini
  have py : 0<comp c.K R us := by
    rw [hv]
    have := Nat.mul_pos (show 0<R^bs.length from Nat.pow_pos (by omega)) hp
    omega
  have lista := (desarma f curso).1
  obtain ⟨eq,dis⟩ := escribe hr (Nat.lt_of_le_of_lt f.pequena g) lista
  exact ⟨_,_,_,_,hw,Nat.le_of_lt le,pa,py,eq,dis,pb,(raster hr g f pr lista hw).mpr curso,
    (acopla hr gt hw (Nat.le_of_lt le)).mpr tr⟩

theorem universal (f : Fiel c (tabla M)) (pr : ∀ r, c.theta<2^r → Prueba c (2^r))
    (hi : 0<i) (hp : 0<p) (u : Nat) :
    Emite i p ↔ ∃ r : Nat, u<2^r ∧ c.theta<2^r ∧ Alineado c (2^r) (2*q i*(p*p)) := by
  constructor
  · intro he
    obtain ⟨w,h⟩ := E21.Universal.anchos hi hp he (u+c.theta)
    obtain ⟨bs,hlen,ht,_,ha⟩ := h w (Nat.le_refl w)
    rw [←hlen] at ha ht
    exact ⟨bs.length+1,by omega,by omega,escritura (bs:=bs) f rfl (by omega) (pr (bs.length+1) (by omega)) ha⟩
  · rintro ⟨r,hu,hg,a⟩
    obtain ⟨Y,bs,b⟩ := lectura f rfl hg (pr r hg) a
    exact (representacion hi hp u).mpr ⟨r,Y,bs,hu,Nat.lt_of_le_of_lt f.umbral hg,b⟩

#print axioms proyeccion
#print axioms acorta
#print axioms acopla
#print axioms par
#print axioms lectura
#print axioms escritura
#print axioms universal
end E22.Armonia
