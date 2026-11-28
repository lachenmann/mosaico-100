import AMAlgebra
import B22Indices
namespace H100AM
open H100.B4 H100.H22B
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem producto_mayor {a b : Int} (ha : 0≤a) (hb : 1≤b) : a≤a*b := by
  have h := Int.mul_le_mul_of_nonneg_left hb ha
  simpa only [Int.mul_one] using h

theorem cuadrado_mayor {a : Int} (ha : 2≤a) : 4≤a*a := by
  have h := Int.mul_le_mul_of_nonneg_left ha (show 0≤a by omega)
  omega

theorem diferencia_cuadrados_positiva {t y : Int} (ht : 0<t) (hy : 0<y) :
    0<(t+y)*(t+y)-1-(t-y)*(t-y) := by
  have h := Int.mul_pos ht hy
  have eq : (t+y)*(t+y)-1-(t-y)*(t-y)=4*(t*y)-1 := by grind
  rw [eq]
  omega

theorem indice_signo {t x y m q : Int} (ht : 2≤t) (hx : 0<x) (hy : 0<y)
    (hm : 2≤m) (hq : 0<q) (eq : y=m*q) (norma : Norma t x y) :
    ∃ i : Nat, 2≤i ∧ X t i=x ∧ Y t i=y ∧ t<y := by
  obtain ⟨i,hi,xi,yi⟩ := indicePos ht hx hy norma
  have hy2 : 2≤y := by have h := producto_mayor (show 0≤m by omega) (show 1≤q by omega); omega
  have hi2 : 2≤i := by
    apply Classical.byContradiction
    intro hn
    have he : i=1 := by omega
    simp [he,YS,XS] at yi
    omega
  have h := monoY t ht hi2
  have y2 : Y t 2=2*t := by simp [YS,XS]; grind
  rw [y2,yi] at h
  exact ⟨i,hi2,xi,yi,by omega⟩
def HojasPos (v : Nat → Int) : Prop :=
  0<v 0 ∧
  0<v 1 ∧
  0<v 2 ∧
  0<v 3 ∧
  0<v 4 ∧
  0<v 5 ∧
  0<v 6 ∧
  0<v 7 ∧
  0<v 8 ∧
  0<v 9 ∧
  0<v 10 ∧
  0<v 11 ∧
  0<v 12 ∧
  0<v 13 ∧
  0<v 14 ∧
  0<v 15 ∧
  0<v 16 ∧
  0<v 17 ∧
  0<v 18 ∧
  0<v 19 ∧
  0<v 20 ∧
  0<v 21 ∧
  0<v 22 ∧
  0<v 23 ∧
  0<v 24 ∧
  0<v 25 ∧
  0<v 26 ∧
  0<v 27 ∧
  0<v 28 ∧
  0<v 29 ∧
  0<v 30 ∧
  0<v 31 ∧
  0<v 32 ∧
  0<v 33 ∧
  0<v 34 ∧
  0<v 35 ∧
  0<v 36 ∧
  0<v 37 ∧
  0<v 38 ∧
  0<v 39 ∧
  0<v 40 ∧
  0<v 41 ∧
  0<v 42 ∧
  0<v 43 ∧
  0<v 44 ∧
  0<v 45 ∧
  0<v 46 ∧
  0<v 47 ∧
  0<v 48 ∧
  0<v 49 ∧
  0<v 50 ∧
  0<v 51 ∧
  0<v 52 ∧
  0<v 53 ∧
  0<v 54 ∧
  0<v 55 ∧
  0<v 56 ∧
  0<v 57 ∧
  0<v 58 ∧
  True
def PuertasPos (v : Nat → Int) : Prop :=
  0<v 59 ∧
  0<v 60 ∧
  0<v 61 ∧
  0<v 62 ∧
  0<v 63 ∧
  0<v 64 ∧
  0<v 65 ∧
  0<v 66 ∧
  0<v 67 ∧
  0<v 68 ∧
  0<v 69 ∧
  0<v 70 ∧
  0<v 71 ∧
  0<v 72 ∧
  0<v 73 ∧
  0<v 74 ∧
  0<v 75 ∧
  0<v 76 ∧
  0<v 77 ∧
  0<v 78 ∧
  0<v 79 ∧
  0<v 80 ∧
  0<v 81 ∧
  0<v 82 ∧
  0<v 83 ∧
  0<v 84 ∧
  0<v 85 ∧
  0<v 86 ∧
  0<v 87 ∧
  0<v 88 ∧
  0<v 89 ∧
  0<v 90 ∧
  0<v 91 ∧
  0<v 92 ∧
  0<v 93 ∧
  0<v 94 ∧
  0<v 95 ∧
  0<v 96 ∧
  0<v 97 ∧
  0<v 98 ∧
  0<v 99 ∧
  0<v 100 ∧
  0<v 101 ∧
  0<v 102 ∧
  0<v 103 ∧
  0<v 104 ∧
  0<v 105 ∧
  0<v 106 ∧
  0<v 107 ∧
  0<v 108 ∧
  0<v 109 ∧
  0<v 110 ∧
  0<v 111 ∧
  0<v 112 ∧
  0<v 113 ∧
  0<v 114 ∧
  0<v 115 ∧
  0<v 116 ∧
  0<v 117 ∧
  0<v 118 ∧
  0<v 119 ∧
  0<v 120 ∧
  0<v 121 ∧
  0<v 122 ∧
  0<v 123 ∧
  0<v 124 ∧
  0<v 125 ∧
  0<v 126 ∧
  0<v 127 ∧
  0<v 128 ∧
  0<v 129 ∧
  0<v 130 ∧
  0<v 131 ∧
  0<v 132 ∧
  0<v 133 ∧
  0<v 134 ∧
  0<v 135 ∧
  0<v 136 ∧
  0<v 137 ∧
  0<v 138 ∧
  0<v 139 ∧
  0<v 140 ∧
  0<v 141 ∧
  0<v 142 ∧
  0<v 143 ∧
  0<v 144 ∧
  0<v 145 ∧
  0<v 146 ∧
  0<v 147 ∧
  0<v 148 ∧
  0<v 149 ∧
  0<v 150 ∧
  0<v 151 ∧
  0<v 152 ∧
  0<v 153 ∧
  0<v 154 ∧
  0<v 155 ∧
  0<v 156 ∧
  0<v 157 ∧
  0<v 158 ∧
  True
theorem positividad (v : Nat → Int) (hh : HojasPos v)
    (c1 : v 47=1) (c2 : v 48=2) (c4 : v 57=4) (c3 : v 58=3) (ct : 4≤v 49)
    (hg : GatesO v) (hc : Comp v) : PuertasPos (cambia v) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,_fin⟩ := hh
  obtain ⟨g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127,g128,g129,g130,g131,g132,g133,g134,g135,g136,g137,g138,g139,g140,g141,g142,g143,g144,g145,g146,g147,g148,g149,g150,g151,g152,g153,g154,g155,g156,g157,g158,_fin⟩ := hg
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,_fin⟩ := hc
  have p59 : 0<v 59 := by rw [g59]; exact Int.mul_pos p48 p12
  have p60 : 0<v 60 := by omega
  have p61 : 0<v 61 := by rw [g61]; exact Int.add_pos p0 p1
  have p62 : 0<v 62 := by rw [g62]; exact Int.mul_pos p61 p61
  have p63 : 0<v 63 := by rw [g63]; exact Int.add_pos p62 p0
  have p64 : 0<v 64 := by omega
  have p65 : 0<v 65 := by rw [g65]; exact Int.mul_pos p2 p7
  have p66 : 0<v 66 := by rw [g66]; exact Int.mul_pos p3 p8
  have p67 : 0<v 67 := by omega
  have p68 : 0<v 68 := by rw [g68]; exact Int.mul_pos p9 p67
  have p69 : 0<v 69 := by omega
  have p70 : 0<v 70 := by rw [g70]; exact Int.mul_pos p10 p67
  have p71 : 0<v 71 := by omega
  have p72 : 0<v 72 := by omega
  have p73 : 0<v 73 := by rw [g73]; exact Int.mul_pos p72 p12
  have p74 : 0<v 74 := by rw [g74]; exact Int.add_pos p63 p73
  have p75 : 0<v 75 := by rw [g75]; exact Int.add_pos p11 p13
  have p76 : 0<v 76 := by rw [g76]; exact Int.add_pos p14 p15
  have p77 : 0<v 77 := by rw [g77]; exact Int.mul_pos p50 p10
  have p78 : 0<v 78 := by rw [g78]; exact Int.mul_pos p3 p53
  have p79 : 0<v 79 := by rw [g79]; exact Int.mul_pos p2 p52
  have p80 : 0<v 80 := by rw [g80]; exact Int.add_pos p51 p79
  have p81 : 0<v 81 := by rw [g81]; exact Int.add_pos p80 p78
  have p82 : 0<v 82 := by rw [g82]; exact Int.mul_pos p14 p81
  have p83 : 0<v 83 := by rw [g83]; exact Int.add_pos p10 p4
  have p84 : 0<v 84 := by rw [g84]; exact Int.mul_pos p55 p83
  have p85 : 0<v 85 := by rw [g85]; exact Int.mul_pos p56 p10
  have p86 : 0<v 86 := by rw [g86]; exact Int.add_pos p85 p16
  have p87 : 0<v 87 := by rw [g87]; exact Int.mul_pos p4 p16
  have p88 : 0<v 88 := by rw [g88]; exact Int.add_pos p87 p14
  have p89 : 0<v 89 := by rw [g89]; exact Int.mul_pos p4 p88
  have p90 : 0<v 90 := by rw [g90]; exact Int.add_pos p89 p9
  have p91 : 0<v 91 := by rw [g91]; exact Int.mul_pos p4 p84
  have p92 : 0<v 92 := by rw [g92]; exact Int.add_pos p91 p15
  have p93 : 0<v 93 := by rw [g93]; exact Int.mul_pos p4 p92
  have p94 : 0<v 94 := by rw [g94]; exact Int.add_pos p93 p59
  have p95 : 0<v 95 := by rw [g95]; exact Int.mul_pos p54 p11
  have p96 : 0<v 96 := by rw [g96]; exact Int.add_pos p9 p95
  have p97 : 0<v 97 := by rw [g97]; exact Int.mul_pos p3 p46
  have p98 : 0<v 98 := by rw [g98]; exact Int.add_pos p97 p96
  have p99 : 0<v 99 := by rw [g99]; exact Int.mul_pos p48 p94
  have p100 : 0<v 100 := by rw [g100]; exact Int.add_pos p90 p99
  have p101 : 0<v 101 := by rw [g101]; exact Int.add_pos p48 p100
  have p102 : 0<v 102 := by rw [g102]; exact Int.mul_pos p100 p101
  have p103 : 0<v 103 := by rw [g103]; exact Int.mul_pos p17 p17
  have p104 : 0<v 104 := by rw [g104]; exact Int.mul_pos p18 p18
  have p105 : 0<v 105 := by rw [g105]; exact Int.mul_pos p102 p104
  have p106 : 0<v 106 := by rw [g106]; exact Int.mul_pos p4 p19
  have p107 : 0<v 107 := by rw [g107]; exact Int.mul_pos p100 p106
  have p108 : 0<v 108 := by omega
  have p109 : 0<v 109 := by rw [g109]; exact Int.mul_pos p20 p20
  have p110 : 0<v 110 := by rw [g110]; exact Int.mul_pos p21 p21
  have p111 : 0<v 111 := by rw [g111]; exact Int.mul_pos p108 p110
  have p112 : 0<v 112 := by rw [g112]; exact Int.add_pos p47 p111
  have p113 : 0<v 113 := by rw [g113]; exact Int.mul_pos p100 p22
  have p114 : 0<v 114 := by rw [g114]; exact Int.add_pos p17 p21
  have p115 : 0<v 115 := by rw [g115]; exact Int.mul_pos p114 p114
  have s114 : 2≤v 114 := by omega
  have s116 : 3≤v 116 := by have h := cuadrado_mayor s114; omega
  have p116 : 0<v 116 := by omega
  have p117 : 0<v 117 := by rw [g117]; exact Int.mul_pos p23 p23
  have p118 : 0<v 118 := by rw [g118]; exact Int.mul_pos p24 p24
  have p119 : 0<v 119 := by rw [g119]; exact Int.mul_pos p116 p118
  have p120 : 0<v 120 := by rw [g120]; exact Int.add_pos p47 p119
  have p121 : 0<v 121 := by rw [g121]; exact Int.mul_pos p21 p25
  have p122 : 0<v 122 := by rw [g122]; exact Int.mul_pos p26 p26
  have p123 : 0<v 123 := by rw [g123]; exact Int.mul_pos p27 p27
  have p124 : 0<v 124 := by rw [g124]; exact Int.mul_pos p116 p123
  have p125 : 0<v 125 := by rw [g125]; exact Int.add_pos p47 p124
  have p126 : 0<v 126 := by omega
  have p127 : 0<v 127 := by rw [g127]; exact Int.mul_pos p126 p124
  have p128 : 0<v 128 := by
    have a := producto_mayor (show 0≤v 116 by omega) (show 1≤v 123 by omega)
    have b := producto_mayor (show 0≤v 124 by omega) (show 1≤v 126 by omega)
    rw [Int.mul_comm (v 124) (v 126)] at b
    omega
  have p129 : 0<v 129 := by rw [g129]; exact Int.mul_pos p127 p128
  have p130 : 0<v 130 := by rw [g130]; exact Int.mul_pos p29 p29
  have p131 : 0<v 131 := by rw [g131]; exact Int.mul_pos p30 p30
  have p132 : 0<v 132 := by rw [g132]; exact Int.mul_pos p129 p131
  have p133 : 0<v 133 := by rw [g133]; exact Int.add_pos p47 p132
  have p134 : 0<v 134 := by rw [g134]; exact Int.mul_pos p118 p31
  have p135 : 0<v 135 := by rw [g135]; exact Int.mul_pos p26 p34
  have p136 : 0<v 136 := by rw [g136]; exact Int.add_pos p135 p24
  have p137 : 0<v 137 := by rw [g137]; exact Int.mul_pos p24 p35
  have p138 : 0<v 138 := by rw [g138]; exact Int.add_pos p100 p137
  have p139 : 0<v 139 := by rw [g139]; exact Int.mul_pos p36 p36
  have p140 : 0<v 140 := by rw [g140]; exact Int.mul_pos p37 p37
  have p141 : 0<v 141 := by rw [g141]; exact Int.mul_pos p116 p140
  have p142 : 0<v 142 := by rw [g142]; exact Int.add_pos p47 p141
  have p143 : 0<v 143 := by rw [g143]; exact Int.mul_pos p100 p38
  have p144 : 0<v 144 := by rw [g144]; exact Int.add_pos p90 p143
  have p145 : 0<v 145 := by omega
  have s17 : 2≤v 17 := by
    apply Classical.byContradiction
    intro h
    have e : v 17=1 := by omega
    rw [g108,g103,e,c1] at p108
    omega
  have s100 : 2≤v 100 := by omega
  have norma : Norma (v 17) (v 20) (v 21) := by
    unfold Norma D; rw [g109,g112,g111,g108,g110,g103,c1] at e13; exact e13
  have eq21 : v 21=v 100*v 22 := by omega
  obtain ⟨indice,indice2,xi,yi,menor⟩ := indice_signo s17 p20 p21 s100 p22 eq21 norma
  have neg146 : v 146<0 := by omega
  have p147 : 0<v 147 := by rw [g147]; exact Int.mul_pos_of_neg_of_neg neg146 neg146
  have p148 : 0<v 148 := by
    rw [g148,g116,g115,g114,g147,g146,c1]
    exact diferencia_cuadrados_positiva p17 p21
  have p151 : 0<v 151 := by rw [g151]; exact Int.mul_pos p148 p41
  have p152 : 0<v 152 := by rw [g152]; exact Int.mul_pos p4 p40
  have p153 : 0<v 153 := by rw [g153]; exact Int.add_pos p151 p152
  have neg149 : v 149<0 := by rw [g149]; exact Int.mul_neg_of_neg_of_pos neg146 p37
  have p150 : 0<v 150 := by omega
  have p154 : 0<v 154 := by rw [g154]; exact Int.mul_pos p57 p43
  have p155 : 0<v 155 := by rw [g155,g154,c4,c3]; omega
  have p156 : 0<v 156 := by rw [g156]; exact Int.mul_pos p155 p152
  have p157 : 0<v 157 := by omega
  have p158 : 0<v 158 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩
  · simpa [cambia] using p59
  · simpa [cambia] using p60
  · simpa [cambia] using p61
  · simpa [cambia] using p62
  · simpa [cambia] using p63
  · simpa [cambia] using p64
  · simpa [cambia] using p65
  · simpa [cambia] using p66
  · simpa [cambia] using p67
  · simpa [cambia] using p68
  · simpa [cambia] using p69
  · simpa [cambia] using p70
  · simpa [cambia] using p71
  · simpa [cambia] using p72
  · simpa [cambia] using p73
  · simpa [cambia] using p74
  · simpa [cambia] using p75
  · simpa [cambia] using p76
  · simpa [cambia] using p77
  · simpa [cambia] using p78
  · simpa [cambia] using p79
  · simpa [cambia] using p80
  · simpa [cambia] using p81
  · simpa [cambia] using p82
  · simpa [cambia] using p83
  · simpa [cambia] using p84
  · simpa [cambia] using p85
  · simpa [cambia] using p86
  · simpa [cambia] using p87
  · simpa [cambia] using p88
  · simpa [cambia] using p89
  · simpa [cambia] using p90
  · simpa [cambia] using p91
  · simpa [cambia] using p92
  · simpa [cambia] using p93
  · simpa [cambia] using p94
  · simpa [cambia] using p95
  · simpa [cambia] using p96
  · simpa [cambia] using p97
  · simpa [cambia] using p98
  · simpa [cambia] using p99
  · simpa [cambia] using p100
  · simpa [cambia] using p101
  · simpa [cambia] using p102
  · simpa [cambia] using p103
  · simpa [cambia] using p104
  · simpa [cambia] using p105
  · simpa [cambia] using p106
  · simpa [cambia] using p107
  · simpa [cambia] using p108
  · simpa [cambia] using p109
  · simpa [cambia] using p110
  · simpa [cambia] using p111
  · simpa [cambia] using p112
  · simpa [cambia] using p113
  · simpa [cambia] using p114
  · simpa [cambia] using p115
  · simpa [cambia] using p116
  · simpa [cambia] using p117
  · simpa [cambia] using p118
  · simpa [cambia] using p119
  · simpa [cambia] using p120
  · simpa [cambia] using p121
  · simpa [cambia] using p122
  · simpa [cambia] using p123
  · simpa [cambia] using p124
  · simpa [cambia] using p125
  · simpa [cambia] using p126
  · simpa [cambia] using p127
  · simpa [cambia] using p128
  · simpa [cambia] using p129
  · simpa [cambia] using p130
  · simpa [cambia] using p131
  · simpa [cambia] using p132
  · simpa [cambia] using p133
  · simpa [cambia] using p134
  · simpa [cambia] using p135
  · simpa [cambia] using p136
  · simpa [cambia] using p137
  · simpa [cambia] using p138
  · simpa [cambia] using p139
  · simpa [cambia] using p140
  · simpa [cambia] using p141
  · simpa [cambia] using p142
  · simpa [cambia] using p143
  · simpa [cambia] using p144
  · simpa [cambia] using p145
  · simpa [cambia] using (show 0< -v 146 by omega)
  · simpa [cambia] using p147
  · simpa [cambia] using p148
  · simpa [cambia] using (show 0< -v 149 by omega)
  · simpa [cambia] using p150
  · simpa [cambia] using p151
  · simpa [cambia] using p152
  · simpa [cambia] using p153
  · simpa [cambia] using p154
  · simpa [cambia] using p155
  · simpa [cambia] using p156
  · simpa [cambia] using p157
  · simpa [cambia] using p158
#print axioms indice_signo
#print axioms positividad
end H100AM
