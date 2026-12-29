module
public import RowBridge
public import QSlider
@[expose] public section
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open SquareGrid
noncomputable section

def Height (h : ℝ) : Prop := -1/2 ≤ h ∧ h ≤ -1/4
def seventh : Box := ⟨-50000000000000000000000000000000000000000000000000000000000000000,-25000000000000000000000000000000000000000000000000000000000000000⟩
def wideChart :Fin 11 → TileBox :=
  ![⟨box 0,box 1,oneBox,zeroBox⟩,
    ⟨box 2,box 3,oneBox,zeroBox⟩,
    ⟨box 4,box 5,oneBox,zeroBox⟩,
    ⟨box 6,box 7,box 21,box 22⟩,
    ⟨box 8,box 9,box 23,box 24⟩,
    ⟨box 10,box 11,oneBox,zeroBox⟩,
    ⟨box 12,seventh,oneBox,zeroBox⟩,
    ⟨box 13,box 14,box 23,box 24⟩,
    ⟨box 15,box 16,oneBox,zeroBox⟩,
    ⟨box 17,box 18,oneBox,zeroBox⟩,
    ⟨box 19,box 20,box 21,box 22⟩]

theorem wideGood {t : Vec 26} {h : ℝ} (he : Enclosed t) (hm : Height h) (i : Fin 11) :
    (wideChart i).Good (board t h i) := by
  have hz : zeroBox.Has (scale*(0:ℝ)) := by simp [Box.Has,zeroBox]
  have ho : oneBox.Has (scale*(1:ℝ)) := by simp [Box.Has,oneBox]
  have hs : seventh.Has (scale*h) := by
    norm_num [Box.Has,seventh,scale]
    constructor <;> linarith [hm.1,hm.2]
  fin_cases i
  · exact ⟨coord he 0,coord he 1,ho,hz⟩
  · exact ⟨coord he 2,coord he 3,ho,hz⟩
  · exact ⟨coord he 4,coord he 5,ho,hz⟩
  · exact ⟨coord he 6,coord he 7,coord he 21,coord he 22⟩
  · exact ⟨coord he 8,coord he 9,coord he 23,coord he 24⟩
  · exact ⟨coord he 10,coord he 11,ho,hz⟩
  · exact ⟨coord he 12,hs,ho,hz⟩
  · exact ⟨coord he 13,coord he 14,coord he 23,coord he 24⟩
  · exact ⟨coord he 15,coord he 16,ho,hz⟩
  · exact ⟨coord he 17,coord he 18,ho,hz⟩
  · exact ⟨coord he 19,coord he 20,coord he 21,coord he 22⟩

abbrev Moves := Fin 11 → Motion
def vecMove (ds : Moves) : Vec 31 :=
  ![(ds 0).dx, (ds 0).dy, (ds 0).s, (ds 1).dx, (ds 1).dy, (ds 1).s, (ds 2).dx, (ds 2).dy, (ds 2).s, (ds 3).dx, (ds 3).dy, (ds 3).s, (ds 4).dx, (ds 4).dy, (ds 4).s, (ds 5).dx, (ds 5).dy, (ds 5).s, (ds 6).dx, (ds 7).dx, (ds 7).dy, (ds 7).s, (ds 8).dx, (ds 8).dy, (ds 8).s, (ds 9).dx, (ds 9).dy, (ds 9).s, (ds 10).dx, (ds 10).dy, (ds 10).s]
def size (ds : Moves) : ℝ := dist (vecMove ds) 0
def moved (t : Vec 26) (h : ℝ) (ds : Moves) (i : Fin 11) : Pose :=
  ((ds i).act (board t h i)).pose

theorem control {ds : Moves} (ok : ∀ i, (ds i).Valid)
    (hz : (ds 6).dy = 0) (hs : (ds 6).s = 0) (lim : size ds ≤ 1/10000)
    (i : Fin 11) : (ds i).Small (size ds) := by
  have h0 : 0 ≤ size ds := dist_nonneg
  have bound (i) : |vecMove ds i| ≤ size ds := by
    simpa only [size,Pi.zero_apply,sub_zero] using delta_bound (vecMove ds) 0 i
  have ay : |(ds 6).dy| ≤ size ds := by rw [hz,abs_zero]; exact h0
  have az : |(ds 6).s| ≤ size ds := by rw [hs,abs_zero]; exact h0
  fin_cases i
  · exact ⟨ok _, bound 0, bound 1, bound 2, lim⟩
  · exact ⟨ok _, bound 3, bound 4, bound 5, lim⟩
  · exact ⟨ok _, bound 6, bound 7, bound 8, lim⟩
  · exact ⟨ok _, bound 9, bound 10, bound 11, lim⟩
  · exact ⟨ok _, bound 12, bound 13, bound 14, lim⟩
  · exact ⟨ok _, bound 15, bound 16, bound 17, lim⟩
  · exact ⟨ok _, bound 18, ay, az, lim⟩
  · exact ⟨ok _, bound 19, bound 20, bound 21, lim⟩
  · exact ⟨ok _, bound 22, bound 23, bound 24, lim⟩
  · exact ⟨ok _, bound 25, bound 26, bound 27, lim⟩
  · exact ⟨ok _, bound 28, bound 29, bound 30, lim⟩

structure Trial (t : Vec 26) (h : ℝ) (ds : Moves) : Prop where
  en : Enclosed t
  ct : Contacts t
  height : Height h
  fix : (ds 6).s = 0
  small : ∀ i, (ds i).Small (size ds)
  pack : Packing (moved t h ds) 1 (t 25)

variable {t : Vec 26} {h : ℝ} {ds : Moves}

theorem Trial.unit (z : Trial t h ds) (i : Fin 11) : (board t h i).Unit :=
  units z.ct h i
theorem Trial.good (z : Trial t h ds) (i : Fin 11) :
    (wideChart i).Good (board t h i) := wideGood z.en z.height i
theorem Trial.upper (z : Trial t h ds) : t 25 ≤ 5/2 := by linarith [radius_bounds z.en]

theorem sum31 (a : Fin 31 → ℤ) (x : Vec 31) :
    (∑ j, (a j:ℝ)*x j) = ((a 0:ℝ)*x 0 + ((a 1:ℝ)*x 1 + ((a 2:ℝ)*x 2 + ((a 3:ℝ)*x 3 + ((a 4:ℝ)*x 4 + ((a 5:ℝ)*x 5 + ((a 6:ℝ)*x 6 + ((a 7:ℝ)*x 7 + ((a 8:ℝ)*x 8 + ((a 9:ℝ)*x 9 + ((a 10:ℝ)*x 10 + ((a 11:ℝ)*x 11 + ((a 12:ℝ)*x 12 + ((a 13:ℝ)*x 13 + ((a 14:ℝ)*x 14 + ((a 15:ℝ)*x 15 + ((a 16:ℝ)*x 16 + ((a 17:ℝ)*x 17 + ((a 18:ℝ)*x 18 + ((a 19:ℝ)*x 19 + ((a 20:ℝ)*x 20 + ((a 21:ℝ)*x 21 + ((a 22:ℝ)*x 22 + ((a 23:ℝ)*x 23 + ((a 24:ℝ)*x 24 + ((a 25:ℝ)*x 25 + ((a 26:ℝ)*x 26 + ((a 27:ℝ)*x 27 + ((a 28:ℝ)*x 28 + ((a 29:ℝ)*x 29 + ((a 30:ℝ)*x 30 + 0))))))))))))))))))))))))))))))) := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,Finset.sum_empty]
  rfl

end
end LocalEleven
