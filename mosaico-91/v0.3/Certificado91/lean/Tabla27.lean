import Std
namespace E27.Terminal
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

structure Valores (α : Type) where
  y15 : α
  y16 : α
  y17 : α
  y18 : α
  y19 : α
  y20 : α
  y21 : α
  y22 : α
  y23 : α
  y24 : α
  y25 : α
  y26 : α
  y27 : α
  y28 : α
  y29 : α
  y30 : α
  y31 : α
  y32 : α
  y33 : α
  y34 : α
  y35 : α
  y36 : α
  y37 : α
  y38 : α
  y39 : α
  y66 : α
  y67 : α
  y68 : α
  y69 : α
  y70 : α
  y71 : α
  y72 : α
  y73 : α
  y74 : α
  y75 : α
  y76 : α
  y77 : α
  y78 : α
  y79 : α
  y80 : α
  y81 : α
  y82 : α
  y83 : α
  y84 : α
  y85 : α
  y86 : α
  y87 : α
  y88 : α
  y89 : α
  y90 : α
  y91 : α
  y92 : α
  y93 : α
  y94 : α
  y95 : α
  y96 : α
  y97 : α
  y98 : α
  y99 : α
  y100 : α
  y101 : α
  y102 : α
  y103 : α
  y104 : α
  y105 : α
  y106 : α

structure Registro (α : Type) [LT α] [Add α] [Mul α] [OfNat α 0] [OfNat α 1]
    [OfNat α 2] [OfNat α 3] [OfNat α 4] (a m J : α) (v : Valores α) : Prop where
  p15 : 0<v.y15
  p16 : 0<v.y16
  p17 : 0<v.y17
  p18 : 0<v.y18
  p19 : 0<v.y19
  p20 : 0<v.y20
  p21 : 0<v.y21
  p22 : 0<v.y22
  p23 : 0<v.y23
  p24 : 0<v.y24
  p25 : 0<v.y25
  p26 : 0<v.y26
  p27 : 0<v.y27
  p28 : 0<v.y28
  p29 : 0<v.y29
  p30 : 0<v.y30
  p31 : 0<v.y31
  p32 : 0<v.y32
  p33 : 0<v.y33
  p34 : 0<v.y34
  p35 : 0<v.y35
  p36 : 0<v.y36
  p37 : 0<v.y37
  p38 : 0<v.y38
  p39 : 0<v.y39
  p66 : 0<v.y66
  p67 : 0<v.y67
  p68 : 0<v.y68
  p69 : 0<v.y69
  p70 : 0<v.y70
  p71 : 0<v.y71
  p72 : 0<v.y72
  p73 : 0<v.y73
  p74 : 0<v.y74
  p75 : 0<v.y75
  p76 : 0<v.y76
  p77 : 0<v.y77
  p78 : 0<v.y78
  p79 : 0<v.y79
  p80 : 0<v.y80
  p81 : 0<v.y81
  p82 : 0<v.y82
  p83 : 0<v.y83
  p84 : 0<v.y84
  p85 : 0<v.y85
  p86 : 0<v.y86
  p87 : 0<v.y87
  p88 : 0<v.y88
  p89 : 0<v.y89
  p90 : 0<v.y90
  p91 : 0<v.y91
  p92 : 0<v.y92
  p93 : 0<v.y93
  p94 : 0<v.y94
  p95 : 0<v.y95
  p96 : 0<v.y96
  p97 : 0<v.y97
  p98 : 0<v.y98
  p99 : 0<v.y99
  p100 : 0<v.y100
  p101 : 0<v.y101
  p102 : 0<v.y102
  p103 : 0<v.y103
  p104 : 0<v.y104
  p105 : 0<v.y105
  p106 : 0<v.y106
  a35 : 2+m=v.y66 -- A035
  a36 : m*v.y66=v.y67 -- A036
  a37 : v.y15*v.y15=v.y68 -- A037
  a38 : v.y16*v.y16=v.y69 -- A038
  a39 : v.y67*v.y69=v.y70 -- A039
  a40 : J*v.y17=v.y71 -- A040
  a41 : m*v.y71=v.y16 -- A041
  a42 : 1+v.y70=v.y68 -- A042
  a43 : v.y18*v.y18=v.y72 -- A043
  a44 : v.y19*v.y19=v.y73 -- A044
  a45 : v.y70*v.y73=v.y74 -- A045
  a46 : 1+v.y74=v.y72 -- A046
  a47 : m*v.y20=v.y19 -- A047
  a48 : v.y15+v.y19=v.y75 -- A048
  a49 : v.y75*v.y75=v.y76 -- A049
  a50 : 1+v.y77=v.y76 -- A050
  a51 : v.y21*v.y21=v.y78 -- A051
  a52 : v.y22*v.y22=v.y79 -- A052
  a53 : v.y77*v.y79=v.y80 -- A053
  a54 : 1+v.y80=v.y78 -- A054
  a55 : v.y19*v.y23=v.y22 -- A055
  a56 : v.y24*v.y24=v.y81 -- A056
  a57 : v.y25*v.y25=v.y82 -- A057
  a58 : v.y77*v.y82=v.y83 -- A058
  a59 : 1+v.y83=v.y81 -- A059
  a60 : 1+v.y84=v.y75 -- A060
  a61 : v.y84*v.y83=v.y85 -- A061
  a62 : 2+v.y86=v.y85 -- A062
  a63 : v.y85*v.y86=v.y87 -- A063
  a64 : v.y26*v.y26=v.y88 -- A064
  a65 : v.y27*v.y27=v.y89 -- A065
  a66 : v.y87*v.y89=v.y90 -- A066
  a67 : 1+v.y90=v.y88 -- A067
  a68 : v.y79*v.y28=v.y25 -- A068
  a69 : v.y24*v.y29=v.y91 -- A069
  a70 : v.y91+v.y22=v.y27 -- A070
  a71 : v.y22*v.y30=v.y92 -- A071
  a72 : m+v.y92=v.y27 -- A072
  a73 : v.y31*v.y31=v.y93 -- A073
  a74 : v.y32*v.y32=v.y94 -- A074
  a75 : v.y77*v.y94=v.y95 -- A075
  a76 : 1+v.y95=v.y93 -- A076
  a77 : m*v.y33=v.y96 -- A077
  a78 : a+v.y96=v.y32 -- A078
  a79 : v.y32+v.y34=v.y21 -- A079
  a80 : v.y15+v.y97=v.y19 -- A080
  a81 : v.y97*v.y97=v.y98 -- A081
  a82 : v.y98+v.y99=v.y77 -- A082
  a83 : v.y97*v.y32=v.y100 -- A083
  a84 : v.y100+v.y101=v.y31 -- A084
  a85 : v.y99*v.y36=v.y102 -- A085
  a86 : J*v.y35=v.y103 -- A086
  a87 : v.y102+v.y103=v.y101 -- A087
  a88 : 4*v.y37=v.y104 -- A088
  a89 : 3+v.y105=v.y104 -- A089
  a90 : v.y105*v.y103=v.y106 -- A090
  a91 : v.y106+v.y38=v.y99 -- A091
  a92 : v.y38+v.y39=v.y103 -- A092

def Filas (a m J : Nat) : Prop := ∃ v : Valores Nat, Registro Nat a m J v
def Enteras (a m J : Int) : Prop := ∃ v : Valores Int, Registro Int a m J v
end E27.Terminal
