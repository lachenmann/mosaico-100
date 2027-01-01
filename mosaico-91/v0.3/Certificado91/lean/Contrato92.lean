import Std

/- Transporte MOSAICO-92. G representa la máscara de la primera fila. -/
namespace Mosaico96.Enlace92

def cumple (R W X d : Nat) : Prop :=
  ∃ t G C Q gd gc : Nat,
    0 < t ∧ 0 < G ∧ 0 < C ∧ 0 < Q ∧ 0 < gd ∧ 0 < gc ∧
    d + gd = R ∧ R*t = W ∧ (R-1)*G = W-1 ∧
    C+gc = t ∧ X+d = W*Q+(R-2)*C ∧ (G &&& C) = 0

end Mosaico96.Enlace92
