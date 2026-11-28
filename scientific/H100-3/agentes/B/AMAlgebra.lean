import Std

namespace H100AM

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def cambia (v : Nat → Int) (i : Nat) : Int := if i=146 ∨ i=149 then -v i else v i

theorem cambia_involucion (v : Nat → Int) : cambia (cambia v)=v := by
  funext i
  simp only [cambia]
  split <;> simp_all

theorem resta_suma (a b c : Int) : (c=a-b) ↔ b+c=a := by omega

theorem resta_opuesta (a b c : Int) : (c=a-b) ↔ a+(-c)=b := by omega

theorem suma_opuesta (a b c : Int) : (c=a+b) ↔ -a+c=b := by omega

def GatesO (v : Nat → Int) : Prop :=
  v 59 = v 48 * v 12 ∧
  v 60 = v 2 - v 49 ∧
  v 61 = v 0 + v 1 ∧
  v 62 = v 61 * v 61 ∧
  v 63 = v 62 + v 0 ∧
  v 64 = v 2 - v 63 ∧
  v 65 = v 2 * v 7 ∧
  v 66 = v 3 * v 8 ∧
  v 67 = v 2 - v 47 ∧
  v 68 = v 9 * v 67 ∧
  v 69 = v 3 - v 47 ∧
  v 70 = v 10 * v 67 ∧
  v 71 = v 4 - v 47 ∧
  v 72 = v 2 - v 48 ∧
  v 73 = v 72 * v 12 ∧
  v 74 = v 63 + v 73 ∧
  v 75 = v 11 + v 13 ∧
  v 76 = v 14 + v 15 ∧
  v 77 = v 50 * v 10 ∧
  v 78 = v 3 * v 53 ∧
  v 79 = v 2 * v 52 ∧
  v 80 = v 51 + v 79 ∧
  v 81 = v 80 + v 78 ∧
  v 82 = v 14 * v 81 ∧
  v 83 = v 10 + v 4 ∧
  v 84 = v 55 * v 83 ∧
  v 85 = v 56 * v 10 ∧
  v 86 = v 85 + v 16 ∧
  v 87 = v 4 * v 16 ∧
  v 88 = v 87 + v 14 ∧
  v 89 = v 4 * v 88 ∧
  v 90 = v 89 + v 9 ∧
  v 91 = v 4 * v 84 ∧
  v 92 = v 91 + v 15 ∧
  v 93 = v 4 * v 92 ∧
  v 94 = v 93 + v 59 ∧
  v 95 = v 54 * v 11 ∧
  v 96 = v 9 + v 95 ∧
  v 97 = v 3 * v 46 ∧
  v 98 = v 97 + v 96 ∧
  v 99 = v 48 * v 94 ∧
  v 100 = v 90 + v 99 ∧
  v 101 = v 48 + v 100 ∧
  v 102 = v 100 * v 101 ∧
  v 103 = v 17 * v 17 ∧
  v 104 = v 18 * v 18 ∧
  v 105 = v 102 * v 104 ∧
  v 106 = v 4 * v 19 ∧
  v 107 = v 100 * v 106 ∧
  v 108 = v 103 - v 47 ∧
  v 109 = v 20 * v 20 ∧
  v 110 = v 21 * v 21 ∧
  v 111 = v 108 * v 110 ∧
  v 112 = v 47 + v 111 ∧
  v 113 = v 100 * v 22 ∧
  v 114 = v 17 + v 21 ∧
  v 115 = v 114 * v 114 ∧
  v 116 = v 115 - v 47 ∧
  v 117 = v 23 * v 23 ∧
  v 118 = v 24 * v 24 ∧
  v 119 = v 116 * v 118 ∧
  v 120 = v 47 + v 119 ∧
  v 121 = v 21 * v 25 ∧
  v 122 = v 26 * v 26 ∧
  v 123 = v 27 * v 27 ∧
  v 124 = v 116 * v 123 ∧
  v 125 = v 47 + v 124 ∧
  v 126 = v 114 - v 47 ∧
  v 127 = v 126 * v 124 ∧
  v 128 = v 127 - v 48 ∧
  v 129 = v 127 * v 128 ∧
  v 130 = v 29 * v 29 ∧
  v 131 = v 30 * v 30 ∧
  v 132 = v 129 * v 131 ∧
  v 133 = v 47 + v 132 ∧
  v 134 = v 118 * v 31 ∧
  v 135 = v 26 * v 34 ∧
  v 136 = v 135 + v 24 ∧
  v 137 = v 24 * v 35 ∧
  v 138 = v 100 + v 137 ∧
  v 139 = v 36 * v 36 ∧
  v 140 = v 37 * v 37 ∧
  v 141 = v 116 * v 140 ∧
  v 142 = v 47 + v 141 ∧
  v 143 = v 100 * v 38 ∧
  v 144 = v 90 + v 143 ∧
  v 145 = v 23 - v 37 ∧
  v 146 = v 17 - v 21 ∧
  v 147 = v 146 * v 146 ∧
  v 148 = v 116 - v 147 ∧
  v 149 = v 146 * v 37 ∧
  v 150 = v 149 + v 36 ∧
  v 151 = v 148 * v 41 ∧
  v 152 = v 4 * v 40 ∧
  v 153 = v 151 + v 152 ∧
  v 154 = v 57 * v 43 ∧
  v 155 = v 154 - v 58 ∧
  v 156 = v 155 * v 152 ∧
  v 157 = v 148 - v 156 ∧
  v 158 = v 152 - v 157 ∧
  True

def GatesAM (v : Nat → Int) : Prop :=
  v 48 * v 12 = v 59 ∧
  v 49 + v 60 = v 2 ∧
  v 0 + v 1 = v 61 ∧
  v 61 * v 61 = v 62 ∧
  v 62 + v 0 = v 63 ∧
  v 63 + v 64 = v 2 ∧
  v 2 * v 7 = v 65 ∧
  v 3 * v 8 = v 66 ∧
  v 47 + v 67 = v 2 ∧
  v 9 * v 67 = v 68 ∧
  v 47 + v 69 = v 3 ∧
  v 10 * v 67 = v 70 ∧
  v 47 + v 71 = v 4 ∧
  v 48 + v 72 = v 2 ∧
  v 72 * v 12 = v 73 ∧
  v 63 + v 73 = v 74 ∧
  v 11 + v 13 = v 75 ∧
  v 14 + v 15 = v 76 ∧
  v 50 * v 10 = v 77 ∧
  v 3 * v 53 = v 78 ∧
  v 2 * v 52 = v 79 ∧
  v 51 + v 79 = v 80 ∧
  v 80 + v 78 = v 81 ∧
  v 14 * v 81 = v 82 ∧
  v 10 + v 4 = v 83 ∧
  v 55 * v 83 = v 84 ∧
  v 56 * v 10 = v 85 ∧
  v 85 + v 16 = v 86 ∧
  v 4 * v 16 = v 87 ∧
  v 87 + v 14 = v 88 ∧
  v 4 * v 88 = v 89 ∧
  v 89 + v 9 = v 90 ∧
  v 4 * v 84 = v 91 ∧
  v 91 + v 15 = v 92 ∧
  v 4 * v 92 = v 93 ∧
  v 93 + v 59 = v 94 ∧
  v 54 * v 11 = v 95 ∧
  v 9 + v 95 = v 96 ∧
  v 3 * v 46 = v 97 ∧
  v 97 + v 96 = v 98 ∧
  v 48 * v 94 = v 99 ∧
  v 90 + v 99 = v 100 ∧
  v 48 + v 100 = v 101 ∧
  v 100 * v 101 = v 102 ∧
  v 17 * v 17 = v 103 ∧
  v 18 * v 18 = v 104 ∧
  v 102 * v 104 = v 105 ∧
  v 4 * v 19 = v 106 ∧
  v 100 * v 106 = v 107 ∧
  v 47 + v 108 = v 103 ∧
  v 20 * v 20 = v 109 ∧
  v 21 * v 21 = v 110 ∧
  v 108 * v 110 = v 111 ∧
  v 47 + v 111 = v 112 ∧
  v 100 * v 22 = v 113 ∧
  v 17 + v 21 = v 114 ∧
  v 114 * v 114 = v 115 ∧
  v 47 + v 116 = v 115 ∧
  v 23 * v 23 = v 117 ∧
  v 24 * v 24 = v 118 ∧
  v 116 * v 118 = v 119 ∧
  v 47 + v 119 = v 120 ∧
  v 21 * v 25 = v 121 ∧
  v 26 * v 26 = v 122 ∧
  v 27 * v 27 = v 123 ∧
  v 116 * v 123 = v 124 ∧
  v 47 + v 124 = v 125 ∧
  v 47 + v 126 = v 114 ∧
  v 126 * v 124 = v 127 ∧
  v 48 + v 128 = v 127 ∧
  v 127 * v 128 = v 129 ∧
  v 29 * v 29 = v 130 ∧
  v 30 * v 30 = v 131 ∧
  v 129 * v 131 = v 132 ∧
  v 47 + v 132 = v 133 ∧
  v 118 * v 31 = v 134 ∧
  v 26 * v 34 = v 135 ∧
  v 135 + v 24 = v 136 ∧
  v 24 * v 35 = v 137 ∧
  v 100 + v 137 = v 138 ∧
  v 36 * v 36 = v 139 ∧
  v 37 * v 37 = v 140 ∧
  v 116 * v 140 = v 141 ∧
  v 47 + v 141 = v 142 ∧
  v 100 * v 38 = v 143 ∧
  v 90 + v 143 = v 144 ∧
  v 37 + v 145 = v 23 ∧
  v 17 + v 146 = v 21 ∧
  v 146 * v 146 = v 147 ∧
  v 147 + v 148 = v 116 ∧
  v 146 * v 37 = v 149 ∧
  v 149 + v 150 = v 36 ∧
  v 148 * v 41 = v 151 ∧
  v 4 * v 40 = v 152 ∧
  v 151 + v 152 = v 153 ∧
  v 57 * v 43 = v 154 ∧
  v 58 + v 155 = v 154 ∧
  v 155 * v 152 = v 156 ∧
  v 156 + v 157 = v 148 ∧
  v 157 + v 158 = v 152 ∧
  True

def Comp (v : Nat → Int) : Prop :=
  v 60=v 5 ∧
  v 64=v 6 ∧
  v 65=v 3 ∧
  v 66=v 4 ∧
  v 68=v 69 ∧
  v 70=v 71 ∧
  v 74=v 11 ∧
  v 75=v 9 ∧
  v 76=v 77 ∧
  v 86=v 82 ∧
  v 14=v 98 ∧
  v 108=v 105 ∧
  v 18=v 107 ∧
  v 109=v 112 ∧
  v 21=v 113 ∧
  v 117=v 120 ∧
  v 24=v 121 ∧
  v 122=v 125 ∧
  v 130=v 133 ∧
  v 27=v 134 ∧
  v 30=v 136 ∧
  v 30=v 138 ∧
  v 139=v 142 ∧
  v 37=v 144 ∧
  v 145=v 39 ∧
  v 150=v 153 ∧
  v 157=v 44 ∧
  v 158=v 45 ∧
  True

theorem comp_cambia (v : Nat → Int) : Comp (cambia v) ↔ Comp v := by rfl

theorem equivalencia_algebraica (v : Nat → Int) : GatesO v ↔ GatesAM (cambia v) := by
  constructor

  · intro h

    obtain ⟨g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127,g128,g129,g130,g131,g132,g133,g134,g135,g136,g137,g138,g139,g140,g141,g142,g143,g144,g145,g146,g147,g148,g149,g150,g151,g152,g153,g154,g155,g156,g157,g158,_fin⟩ := h

    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩

    · simp [cambia] at g59 ⊢

      exact g59.symm

    · simp [cambia] at g60 ⊢

      exact (resta_suma _ _ _).mp g60

    · simp [cambia] at g61 ⊢

      exact g61.symm

    · simp [cambia] at g62 ⊢

      exact g62.symm

    · simp [cambia] at g63 ⊢

      exact g63.symm

    · simp [cambia] at g64 ⊢

      exact (resta_suma _ _ _).mp g64

    · simp [cambia] at g65 ⊢

      exact g65.symm

    · simp [cambia] at g66 ⊢

      exact g66.symm

    · simp [cambia] at g67 ⊢

      exact (resta_suma _ _ _).mp g67

    · simp [cambia] at g68 ⊢

      exact g68.symm

    · simp [cambia] at g69 ⊢

      exact (resta_suma _ _ _).mp g69

    · simp [cambia] at g70 ⊢

      exact g70.symm

    · simp [cambia] at g71 ⊢

      exact (resta_suma _ _ _).mp g71

    · simp [cambia] at g72 ⊢

      exact (resta_suma _ _ _).mp g72

    · simp [cambia] at g73 ⊢

      exact g73.symm

    · simp [cambia] at g74 ⊢

      exact g74.symm

    · simp [cambia] at g75 ⊢

      exact g75.symm

    · simp [cambia] at g76 ⊢

      exact g76.symm

    · simp [cambia] at g77 ⊢

      exact g77.symm

    · simp [cambia] at g78 ⊢

      exact g78.symm

    · simp [cambia] at g79 ⊢

      exact g79.symm

    · simp [cambia] at g80 ⊢

      exact g80.symm

    · simp [cambia] at g81 ⊢

      exact g81.symm

    · simp [cambia] at g82 ⊢

      exact g82.symm

    · simp [cambia] at g83 ⊢

      exact g83.symm

    · simp [cambia] at g84 ⊢

      exact g84.symm

    · simp [cambia] at g85 ⊢

      exact g85.symm

    · simp [cambia] at g86 ⊢

      exact g86.symm

    · simp [cambia] at g87 ⊢

      exact g87.symm

    · simp [cambia] at g88 ⊢

      exact g88.symm

    · simp [cambia] at g89 ⊢

      exact g89.symm

    · simp [cambia] at g90 ⊢

      exact g90.symm

    · simp [cambia] at g91 ⊢

      exact g91.symm

    · simp [cambia] at g92 ⊢

      exact g92.symm

    · simp [cambia] at g93 ⊢

      exact g93.symm

    · simp [cambia] at g94 ⊢

      exact g94.symm

    · simp [cambia] at g95 ⊢

      exact g95.symm

    · simp [cambia] at g96 ⊢

      exact g96.symm

    · simp [cambia] at g97 ⊢

      exact g97.symm

    · simp [cambia] at g98 ⊢

      exact g98.symm

    · simp [cambia] at g99 ⊢

      exact g99.symm

    · simp [cambia] at g100 ⊢

      exact g100.symm

    · simp [cambia] at g101 ⊢

      exact g101.symm

    · simp [cambia] at g102 ⊢

      exact g102.symm

    · simp [cambia] at g103 ⊢

      exact g103.symm

    · simp [cambia] at g104 ⊢

      exact g104.symm

    · simp [cambia] at g105 ⊢

      exact g105.symm

    · simp [cambia] at g106 ⊢

      exact g106.symm

    · simp [cambia] at g107 ⊢

      exact g107.symm

    · simp [cambia] at g108 ⊢

      exact (resta_suma _ _ _).mp g108

    · simp [cambia] at g109 ⊢

      exact g109.symm

    · simp [cambia] at g110 ⊢

      exact g110.symm

    · simp [cambia] at g111 ⊢

      exact g111.symm

    · simp [cambia] at g112 ⊢

      exact g112.symm

    · simp [cambia] at g113 ⊢

      exact g113.symm

    · simp [cambia] at g114 ⊢

      exact g114.symm

    · simp [cambia] at g115 ⊢

      exact g115.symm

    · simp [cambia] at g116 ⊢

      exact (resta_suma _ _ _).mp g116

    · simp [cambia] at g117 ⊢

      exact g117.symm

    · simp [cambia] at g118 ⊢

      exact g118.symm

    · simp [cambia] at g119 ⊢

      exact g119.symm

    · simp [cambia] at g120 ⊢

      exact g120.symm

    · simp [cambia] at g121 ⊢

      exact g121.symm

    · simp [cambia] at g122 ⊢

      exact g122.symm

    · simp [cambia] at g123 ⊢

      exact g123.symm

    · simp [cambia] at g124 ⊢

      exact g124.symm

    · simp [cambia] at g125 ⊢

      exact g125.symm

    · simp [cambia] at g126 ⊢

      exact (resta_suma _ _ _).mp g126

    · simp [cambia] at g127 ⊢

      exact g127.symm

    · simp [cambia] at g128 ⊢

      exact (resta_suma _ _ _).mp g128

    · simp [cambia] at g129 ⊢

      exact g129.symm

    · simp [cambia] at g130 ⊢

      exact g130.symm

    · simp [cambia] at g131 ⊢

      exact g131.symm

    · simp [cambia] at g132 ⊢

      exact g132.symm

    · simp [cambia] at g133 ⊢

      exact g133.symm

    · simp [cambia] at g134 ⊢

      exact g134.symm

    · simp [cambia] at g135 ⊢

      exact g135.symm

    · simp [cambia] at g136 ⊢

      exact g136.symm

    · simp [cambia] at g137 ⊢

      exact g137.symm

    · simp [cambia] at g138 ⊢

      exact g138.symm

    · simp [cambia] at g139 ⊢

      exact g139.symm

    · simp [cambia] at g140 ⊢

      exact g140.symm

    · simp [cambia] at g141 ⊢

      exact g141.symm

    · simp [cambia] at g142 ⊢

      exact g142.symm

    · simp [cambia] at g143 ⊢

      exact g143.symm

    · simp [cambia] at g144 ⊢

      exact g144.symm

    · simp [cambia] at g145 ⊢

      exact (resta_suma _ _ _).mp g145

    · simp [cambia] at g146 ⊢

      exact (resta_opuesta _ _ _).mp g146

    · simp [cambia] at g147 ⊢

      simpa only [Int.neg_mul_neg] using g147.symm

    · simp [cambia] at g148 ⊢

      exact (resta_suma _ _ _).mp g148

    · simp [cambia] at g149 ⊢

      simpa only [Int.neg_mul,Int.neg_neg] using congrArg (fun x : Int => -x) g149.symm

    · simp [cambia] at g150 ⊢

      exact (suma_opuesta _ _ _).mp g150

    · simp [cambia] at g151 ⊢

      exact g151.symm

    · simp [cambia] at g152 ⊢

      exact g152.symm

    · simp [cambia] at g153 ⊢

      exact g153.symm

    · simp [cambia] at g154 ⊢

      exact g154.symm

    · simp [cambia] at g155 ⊢

      exact (resta_suma _ _ _).mp g155

    · simp [cambia] at g156 ⊢

      exact g156.symm

    · simp [cambia] at g157 ⊢

      exact (resta_suma _ _ _).mp g157

    · simp [cambia] at g158 ⊢

      exact (resta_suma _ _ _).mp g158

  · intro h

    obtain ⟨g59,g60,g61,g62,g63,g64,g65,g66,g67,g68,g69,g70,g71,g72,g73,g74,g75,g76,g77,g78,g79,g80,g81,g82,g83,g84,g85,g86,g87,g88,g89,g90,g91,g92,g93,g94,g95,g96,g97,g98,g99,g100,g101,g102,g103,g104,g105,g106,g107,g108,g109,g110,g111,g112,g113,g114,g115,g116,g117,g118,g119,g120,g121,g122,g123,g124,g125,g126,g127,g128,g129,g130,g131,g132,g133,g134,g135,g136,g137,g138,g139,g140,g141,g142,g143,g144,g145,g146,g147,g148,g149,g150,g151,g152,g153,g154,g155,g156,g157,g158,_fin⟩ := h

    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,trivial⟩

    · simp [cambia] at g59 ⊢

      exact g59.symm

    · simp [cambia] at g60 ⊢

      exact (resta_suma _ _ _).mpr g60

    · simp [cambia] at g61 ⊢

      exact g61.symm

    · simp [cambia] at g62 ⊢

      exact g62.symm

    · simp [cambia] at g63 ⊢

      exact g63.symm

    · simp [cambia] at g64 ⊢

      exact (resta_suma _ _ _).mpr g64

    · simp [cambia] at g65 ⊢

      exact g65.symm

    · simp [cambia] at g66 ⊢

      exact g66.symm

    · simp [cambia] at g67 ⊢

      exact (resta_suma _ _ _).mpr g67

    · simp [cambia] at g68 ⊢

      exact g68.symm

    · simp [cambia] at g69 ⊢

      exact (resta_suma _ _ _).mpr g69

    · simp [cambia] at g70 ⊢

      exact g70.symm

    · simp [cambia] at g71 ⊢

      exact (resta_suma _ _ _).mpr g71

    · simp [cambia] at g72 ⊢

      exact (resta_suma _ _ _).mpr g72

    · simp [cambia] at g73 ⊢

      exact g73.symm

    · simp [cambia] at g74 ⊢

      exact g74.symm

    · simp [cambia] at g75 ⊢

      exact g75.symm

    · simp [cambia] at g76 ⊢

      exact g76.symm

    · simp [cambia] at g77 ⊢

      exact g77.symm

    · simp [cambia] at g78 ⊢

      exact g78.symm

    · simp [cambia] at g79 ⊢

      exact g79.symm

    · simp [cambia] at g80 ⊢

      exact g80.symm

    · simp [cambia] at g81 ⊢

      exact g81.symm

    · simp [cambia] at g82 ⊢

      exact g82.symm

    · simp [cambia] at g83 ⊢

      exact g83.symm

    · simp [cambia] at g84 ⊢

      exact g84.symm

    · simp [cambia] at g85 ⊢

      exact g85.symm

    · simp [cambia] at g86 ⊢

      exact g86.symm

    · simp [cambia] at g87 ⊢

      exact g87.symm

    · simp [cambia] at g88 ⊢

      exact g88.symm

    · simp [cambia] at g89 ⊢

      exact g89.symm

    · simp [cambia] at g90 ⊢

      exact g90.symm

    · simp [cambia] at g91 ⊢

      exact g91.symm

    · simp [cambia] at g92 ⊢

      exact g92.symm

    · simp [cambia] at g93 ⊢

      exact g93.symm

    · simp [cambia] at g94 ⊢

      exact g94.symm

    · simp [cambia] at g95 ⊢

      exact g95.symm

    · simp [cambia] at g96 ⊢

      exact g96.symm

    · simp [cambia] at g97 ⊢

      exact g97.symm

    · simp [cambia] at g98 ⊢

      exact g98.symm

    · simp [cambia] at g99 ⊢

      exact g99.symm

    · simp [cambia] at g100 ⊢

      exact g100.symm

    · simp [cambia] at g101 ⊢

      exact g101.symm

    · simp [cambia] at g102 ⊢

      exact g102.symm

    · simp [cambia] at g103 ⊢

      exact g103.symm

    · simp [cambia] at g104 ⊢

      exact g104.symm

    · simp [cambia] at g105 ⊢

      exact g105.symm

    · simp [cambia] at g106 ⊢

      exact g106.symm

    · simp [cambia] at g107 ⊢

      exact g107.symm

    · simp [cambia] at g108 ⊢

      exact (resta_suma _ _ _).mpr g108

    · simp [cambia] at g109 ⊢

      exact g109.symm

    · simp [cambia] at g110 ⊢

      exact g110.symm

    · simp [cambia] at g111 ⊢

      exact g111.symm

    · simp [cambia] at g112 ⊢

      exact g112.symm

    · simp [cambia] at g113 ⊢

      exact g113.symm

    · simp [cambia] at g114 ⊢

      exact g114.symm

    · simp [cambia] at g115 ⊢

      exact g115.symm

    · simp [cambia] at g116 ⊢

      exact (resta_suma _ _ _).mpr g116

    · simp [cambia] at g117 ⊢

      exact g117.symm

    · simp [cambia] at g118 ⊢

      exact g118.symm

    · simp [cambia] at g119 ⊢

      exact g119.symm

    · simp [cambia] at g120 ⊢

      exact g120.symm

    · simp [cambia] at g121 ⊢

      exact g121.symm

    · simp [cambia] at g122 ⊢

      exact g122.symm

    · simp [cambia] at g123 ⊢

      exact g123.symm

    · simp [cambia] at g124 ⊢

      exact g124.symm

    · simp [cambia] at g125 ⊢

      exact g125.symm

    · simp [cambia] at g126 ⊢

      exact (resta_suma _ _ _).mpr g126

    · simp [cambia] at g127 ⊢

      exact g127.symm

    · simp [cambia] at g128 ⊢

      exact (resta_suma _ _ _).mpr g128

    · simp [cambia] at g129 ⊢

      exact g129.symm

    · simp [cambia] at g130 ⊢

      exact g130.symm

    · simp [cambia] at g131 ⊢

      exact g131.symm

    · simp [cambia] at g132 ⊢

      exact g132.symm

    · simp [cambia] at g133 ⊢

      exact g133.symm

    · simp [cambia] at g134 ⊢

      exact g134.symm

    · simp [cambia] at g135 ⊢

      exact g135.symm

    · simp [cambia] at g136 ⊢

      exact g136.symm

    · simp [cambia] at g137 ⊢

      exact g137.symm

    · simp [cambia] at g138 ⊢

      exact g138.symm

    · simp [cambia] at g139 ⊢

      exact g139.symm

    · simp [cambia] at g140 ⊢

      exact g140.symm

    · simp [cambia] at g141 ⊢

      exact g141.symm

    · simp [cambia] at g142 ⊢

      exact g142.symm

    · simp [cambia] at g143 ⊢

      exact g143.symm

    · simp [cambia] at g144 ⊢

      exact g144.symm

    · simp [cambia] at g145 ⊢

      exact (resta_suma _ _ _).mpr g145

    · simp [cambia] at g146 ⊢

      exact (resta_opuesta _ _ _).mpr g146

    · simp [cambia] at g147 ⊢

      simpa only [Int.neg_mul_neg] using g147.symm

    · simp [cambia] at g148 ⊢

      exact (resta_suma _ _ _).mpr g148

    · simp [cambia] at g149 ⊢

      simpa only [Int.neg_mul,Int.neg_neg] using congrArg (fun x : Int => -x) g149.symm

    · simp [cambia] at g150 ⊢

      exact (suma_opuesta _ _ _).mpr g150

    · simp [cambia] at g151 ⊢

      exact g151.symm

    · simp [cambia] at g152 ⊢

      exact g152.symm

    · simp [cambia] at g153 ⊢

      exact g153.symm

    · simp [cambia] at g154 ⊢

      exact g154.symm

    · simp [cambia] at g155 ⊢

      exact (resta_suma _ _ _).mpr g155

    · simp [cambia] at g156 ⊢

      exact g156.symm

    · simp [cambia] at g157 ⊢

      exact (resta_suma _ _ _).mpr g157

    · simp [cambia] at g158 ⊢

      exact (resta_suma _ _ _).mpr g158

theorem am_a_original (v : Nat → Int) : GatesAM v ↔ GatesO (cambia v) := by
  simpa only [cambia_involucion] using (equivalencia_algebraica (cambia v)).symm

def HojasIguales (u v : Nat → Int) : Prop :=
  u 0=v 0 ∧
  u 1=v 1 ∧
  u 2=v 2 ∧
  u 3=v 3 ∧
  u 4=v 4 ∧
  u 5=v 5 ∧
  u 6=v 6 ∧
  u 7=v 7 ∧
  u 8=v 8 ∧
  u 9=v 9 ∧
  u 10=v 10 ∧
  u 11=v 11 ∧
  u 12=v 12 ∧
  u 13=v 13 ∧
  u 14=v 14 ∧
  u 15=v 15 ∧
  u 16=v 16 ∧
  u 17=v 17 ∧
  u 18=v 18 ∧
  u 19=v 19 ∧
  u 20=v 20 ∧
  u 21=v 21 ∧
  u 22=v 22 ∧
  u 23=v 23 ∧
  u 24=v 24 ∧
  u 25=v 25 ∧
  u 26=v 26 ∧
  u 27=v 27 ∧
  u 28=v 28 ∧
  u 29=v 29 ∧
  u 30=v 30 ∧
  u 31=v 31 ∧
  u 32=v 32 ∧
  u 33=v 33 ∧
  u 34=v 34 ∧
  u 35=v 35 ∧
  u 36=v 36 ∧
  u 37=v 37 ∧
  u 38=v 38 ∧
  u 39=v 39 ∧
  u 40=v 40 ∧
  u 41=v 41 ∧
  u 42=v 42 ∧
  u 43=v 43 ∧
  u 44=v 44 ∧
  u 45=v 45 ∧
  u 46=v 46 ∧
  u 47=v 47 ∧
  u 48=v 48 ∧
  u 49=v 49 ∧
  u 50=v 50 ∧
  u 51=v 51 ∧
  u 52=v 52 ∧
  u 53=v 53 ∧
  u 54=v 54 ∧
  u 55=v 55 ∧
  u 56=v 56 ∧
  u 57=v 57 ∧
  u 58=v 58 ∧
  True

theorem comparaciones_unicas {u v : Nat → Int} (hh : HojasIguales u v)
    (hu : GatesO u) (hv : GatesO v) : Comp u ↔ Comp v := by

  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,h44,h45,h46,h47,h48,h49,h50,h51,h52,h53,h54,h55,h56,h57,h58,_fin⟩ := hh

  obtain ⟨u59,u60,u61,u62,u63,u64,u65,u66,u67,u68,u69,u70,u71,u72,u73,u74,u75,u76,u77,u78,u79,u80,u81,u82,u83,u84,u85,u86,u87,u88,u89,u90,u91,u92,u93,u94,u95,u96,u97,u98,u99,u100,u101,u102,u103,u104,u105,u106,u107,u108,u109,u110,u111,u112,u113,u114,u115,u116,u117,u118,u119,u120,u121,u122,u123,u124,u125,u126,u127,u128,u129,u130,u131,u132,u133,u134,u135,u136,u137,u138,u139,u140,u141,u142,u143,u144,u145,u146,u147,u148,u149,u150,u151,u152,u153,u154,u155,u156,u157,u158,_fin⟩ := hu

  obtain ⟨v59,v60,v61,v62,v63,v64,v65,v66,v67,v68,v69,v70,v71,v72,v73,v74,v75,v76,v77,v78,v79,v80,v81,v82,v83,v84,v85,v86,v87,v88,v89,v90,v91,v92,v93,v94,v95,v96,v97,v98,v99,v100,v101,v102,v103,v104,v105,v106,v107,v108,v109,v110,v111,v112,v113,v114,v115,v116,v117,v118,v119,v120,v121,v122,v123,v124,v125,v126,v127,v128,v129,v130,v131,v132,v133,v134,v135,v136,v137,v138,v139,v140,v141,v142,v143,v144,v145,v146,v147,v148,v149,v150,v151,v152,v153,v154,v155,v156,v157,v158,_fin⟩ := hv

  have h59 : u 59=v 59 := by rw [u59,v59,h48,h12]

  have h60 : u 60=v 60 := by rw [u60,v60,h2,h49]

  have h61 : u 61=v 61 := by rw [u61,v61,h0,h1]

  have h62 : u 62=v 62 := by rw [u62,v62,h61]

  have h63 : u 63=v 63 := by rw [u63,v63,h62,h0]

  have h64 : u 64=v 64 := by rw [u64,v64,h2,h63]

  have h65 : u 65=v 65 := by rw [u65,v65,h2,h7]

  have h66 : u 66=v 66 := by rw [u66,v66,h3,h8]

  have h67 : u 67=v 67 := by rw [u67,v67,h2,h47]

  have h68 : u 68=v 68 := by rw [u68,v68,h9,h67]

  have h69 : u 69=v 69 := by rw [u69,v69,h3,h47]

  have h70 : u 70=v 70 := by rw [u70,v70,h10,h67]

  have h71 : u 71=v 71 := by rw [u71,v71,h4,h47]

  have h72 : u 72=v 72 := by rw [u72,v72,h2,h48]

  have h73 : u 73=v 73 := by rw [u73,v73,h72,h12]

  have h74 : u 74=v 74 := by rw [u74,v74,h63,h73]

  have h75 : u 75=v 75 := by rw [u75,v75,h11,h13]

  have h76 : u 76=v 76 := by rw [u76,v76,h14,h15]

  have h77 : u 77=v 77 := by rw [u77,v77,h50,h10]

  have h78 : u 78=v 78 := by rw [u78,v78,h3,h53]

  have h79 : u 79=v 79 := by rw [u79,v79,h2,h52]

  have h80 : u 80=v 80 := by rw [u80,v80,h51,h79]

  have h81 : u 81=v 81 := by rw [u81,v81,h80,h78]

  have h82 : u 82=v 82 := by rw [u82,v82,h14,h81]

  have h83 : u 83=v 83 := by rw [u83,v83,h10,h4]

  have h84 : u 84=v 84 := by rw [u84,v84,h55,h83]

  have h85 : u 85=v 85 := by rw [u85,v85,h56,h10]

  have h86 : u 86=v 86 := by rw [u86,v86,h85,h16]

  have h87 : u 87=v 87 := by rw [u87,v87,h4,h16]

  have h88 : u 88=v 88 := by rw [u88,v88,h87,h14]

  have h89 : u 89=v 89 := by rw [u89,v89,h4,h88]

  have h90 : u 90=v 90 := by rw [u90,v90,h89,h9]

  have h91 : u 91=v 91 := by rw [u91,v91,h4,h84]

  have h92 : u 92=v 92 := by rw [u92,v92,h91,h15]

  have h93 : u 93=v 93 := by rw [u93,v93,h4,h92]

  have h94 : u 94=v 94 := by rw [u94,v94,h93,h59]

  have h95 : u 95=v 95 := by rw [u95,v95,h54,h11]

  have h96 : u 96=v 96 := by rw [u96,v96,h9,h95]

  have h97 : u 97=v 97 := by rw [u97,v97,h3,h46]

  have h98 : u 98=v 98 := by rw [u98,v98,h97,h96]

  have h99 : u 99=v 99 := by rw [u99,v99,h48,h94]

  have h100 : u 100=v 100 := by rw [u100,v100,h90,h99]

  have h101 : u 101=v 101 := by rw [u101,v101,h48,h100]

  have h102 : u 102=v 102 := by rw [u102,v102,h100,h101]

  have h103 : u 103=v 103 := by rw [u103,v103,h17]

  have h104 : u 104=v 104 := by rw [u104,v104,h18]

  have h105 : u 105=v 105 := by rw [u105,v105,h102,h104]

  have h106 : u 106=v 106 := by rw [u106,v106,h4,h19]

  have h107 : u 107=v 107 := by rw [u107,v107,h100,h106]

  have h108 : u 108=v 108 := by rw [u108,v108,h103,h47]

  have h109 : u 109=v 109 := by rw [u109,v109,h20]

  have h110 : u 110=v 110 := by rw [u110,v110,h21]

  have h111 : u 111=v 111 := by rw [u111,v111,h108,h110]

  have h112 : u 112=v 112 := by rw [u112,v112,h47,h111]

  have h113 : u 113=v 113 := by rw [u113,v113,h100,h22]

  have h114 : u 114=v 114 := by rw [u114,v114,h17,h21]

  have h115 : u 115=v 115 := by rw [u115,v115,h114]

  have h116 : u 116=v 116 := by rw [u116,v116,h115,h47]

  have h117 : u 117=v 117 := by rw [u117,v117,h23]

  have h118 : u 118=v 118 := by rw [u118,v118,h24]

  have h119 : u 119=v 119 := by rw [u119,v119,h116,h118]

  have h120 : u 120=v 120 := by rw [u120,v120,h47,h119]

  have h121 : u 121=v 121 := by rw [u121,v121,h21,h25]

  have h122 : u 122=v 122 := by rw [u122,v122,h26]

  have h123 : u 123=v 123 := by rw [u123,v123,h27]

  have h124 : u 124=v 124 := by rw [u124,v124,h116,h123]

  have h125 : u 125=v 125 := by rw [u125,v125,h47,h124]

  have h126 : u 126=v 126 := by rw [u126,v126,h114,h47]

  have h127 : u 127=v 127 := by rw [u127,v127,h126,h124]

  have h128 : u 128=v 128 := by rw [u128,v128,h127,h48]

  have h129 : u 129=v 129 := by rw [u129,v129,h127,h128]

  have h130 : u 130=v 130 := by rw [u130,v130,h29]

  have h131 : u 131=v 131 := by rw [u131,v131,h30]

  have h132 : u 132=v 132 := by rw [u132,v132,h129,h131]

  have h133 : u 133=v 133 := by rw [u133,v133,h47,h132]

  have h134 : u 134=v 134 := by rw [u134,v134,h118,h31]

  have h135 : u 135=v 135 := by rw [u135,v135,h26,h34]

  have h136 : u 136=v 136 := by rw [u136,v136,h135,h24]

  have h137 : u 137=v 137 := by rw [u137,v137,h24,h35]

  have h138 : u 138=v 138 := by rw [u138,v138,h100,h137]

  have h139 : u 139=v 139 := by rw [u139,v139,h36]

  have h140 : u 140=v 140 := by rw [u140,v140,h37]

  have h141 : u 141=v 141 := by rw [u141,v141,h116,h140]

  have h142 : u 142=v 142 := by rw [u142,v142,h47,h141]

  have h143 : u 143=v 143 := by rw [u143,v143,h100,h38]

  have h144 : u 144=v 144 := by rw [u144,v144,h90,h143]

  have h145 : u 145=v 145 := by rw [u145,v145,h23,h37]

  have h146 : u 146=v 146 := by rw [u146,v146,h17,h21]

  have h147 : u 147=v 147 := by rw [u147,v147,h146]

  have h148 : u 148=v 148 := by rw [u148,v148,h116,h147]

  have h149 : u 149=v 149 := by rw [u149,v149,h146,h37]

  have h150 : u 150=v 150 := by rw [u150,v150,h149,h36]

  have h151 : u 151=v 151 := by rw [u151,v151,h148,h41]

  have h152 : u 152=v 152 := by rw [u152,v152,h4,h40]

  have h153 : u 153=v 153 := by rw [u153,v153,h151,h152]

  have h154 : u 154=v 154 := by rw [u154,v154,h57,h43]

  have h155 : u 155=v 155 := by rw [u155,v155,h154,h58]

  have h156 : u 156=v 156 := by rw [u156,v156,h155,h152]

  have h157 : u 157=v 157 := by rw [u157,v157,h148,h156]

  have h158 : u 158=v 158 := by rw [u158,v158,h152,h157]

  simp only [Comp,h3,h4,h5,h6,h9,h11,h14,h18,h21,h24,h27,h30,h37,h39,h44,h45,h60,h64,h65,h66,h68,h69,h70,h71,h74,h75,h76,h77,h82,h86,h98,h105,h107,h108,h109,h112,h113,h117,h120,h121,h122,h125,h130,h133,h134,h136,h138,h139,h142,h144,h145,h150,h153,h157,h158]

#print axioms equivalencia_algebraica

#print axioms comparaciones_unicas

end H100AM
