import Ajuste117
import Pell117

namespace H22.Certificado117
open H100 H100.H22B

theorem equivalencia : EquivPuntos117 := by
  intro a x y m hm ha hma hmy hx hy
  have misma := (H117.ancla_iff a x y m hm ha hma hmy hx hy).trans
    (H22B.ancla_iff a x y m hm ha hma hmy hx hy).symm
  apply Iff.trans _ misma
  constructor
  · rintro ⟨u,v,s,z,h,q,r,dom,n1,n2,n3,ev,eq,er⟩
    exact ⟨⟨u,v,s,z,h,q,r,dom,n1,n2,n3,ev,eq,er⟩⟩
  · rintro ⟨⟨u,v,s,z,h,q,r,dom,n1,n2,n3,ev,eq,er⟩⟩
    exact ⟨u,v,s,z,h,q,r,dom,n1,n2,n3,ev,eq,er⟩

end H22.Certificado117
