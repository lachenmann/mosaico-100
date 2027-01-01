import Conteo21
namespace E21.Borde
open E18.Cinta E18.Puente E17.Fichas E21.Concreta E21.Universal
open Etapa15 H11.Fuente Mosaico96 Mosaico96.Enlace
variable {A Q : Type}

inductive Usa (L : List (Pieza A Q)) : Nat → H Q → List (V A) → List (V A) → Prop where
  | fin {xs} : Usa L 0 .cero (.cero::xs) []
  | mas {h x e y xs ys n} : (h,x,e,y)∈L → Usa L n e xs ys → Usa L (n+1) h (x::xs) (y::ys)

theorem equiv {T : Tabla A Q} {L : List (Pieza A Q)}
    (f : ∀ o e n u, (o,n,e,u)∈L ↔ Regla T o n e u)
    {n h xs ys} : Usa L n h xs ys ↔ Linea T n h xs ys := by
  constructor
  · intro a
    induction a with
    | fin => exact .fin
    | mas e _ ih => exact .mas ((f _ _ _ _).mp e) ih
  · intro a
    induction a with
    | fin => exact .fin
    | mas e _ ih => exact .mas ((f _ _ _ _).mpr e) ih

def Tejado (L : List (Pieza A Q)) (bs : List Bool) : Prop :=
  bs≠[] ∧ ∃ n zs, Usa L (bs.length+n) .cero
       (List.replicate bs.length .cero ++ (bs.map V.semilla ++ zs)) (bs.map V.semilla ++ zs)

theorem tejado {bs : List Bool} : Tejado fichas bs ↔ Techo M bs := by
  unfold Tejado Techo Plano
  simp only [List.length_map]
  exact and_congr_right (fun _ => exists_congr fun _ => exists_congr fun _ => equiv exacta)

def Verifica (L : List (Pieza A Q)) (d B X : Nat) (bs : List Bool) : Prop :=
  Tejado L bs ∧ X % B^bs.length=semillas B (bs.map entero) ∧
    Enlace92.cumple B (B^bs.length) X d

theorem forma {bs : List Bool} {B X d : Nat} :
    Verifica fichas d B X bs ↔ CierrePlano M d B X bs :=
  and_congr_left (fun _ => tejado)

theorem representacion {i p : Nat} (hi : 0<i) (hp : 0<p) (u : Nat) :
    Emite i p ↔ ∃ r X bs, u<2^r ∧ 16<2^r ∧
      Verifica fichas (2*q i*(p*p)) (2^r) X bs := by
  rw [cierre hi hp u]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forma.symm

theorem testigo :
    ∃ L : List (Pieza (C ST GT) (K ST)), L.length=277757 ∧
      ∀ i p : Nat, 0<i → 0<p → ∀ u : Nat, (Emite i p ↔ ∃ r X bs, u<2^r ∧ 16<2^r ∧
      Verifica L (2*q i*(p*p)) (2^r) X bs) :=
  ⟨fichas,E21.Conteo.cantidad, fun _ _ hi hp u => representacion hi hp u⟩

#print axioms equiv
#print axioms tejado
#print axioms forma
#print axioms representacion
#print axioms testigo
end E21.Borde
