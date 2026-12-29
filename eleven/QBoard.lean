module
public import QBox
@[expose] public section
namespace ElevenRoot
open Quadratic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

noncomputable section

def board (t : Vec 26) (h : ℝ) : Fin 11 → Tile :=
  ![⟨t 0,t 1,1,0⟩,
    ⟨t 2,t 3,1,0⟩,
    ⟨t 4,t 5,1,0⟩,
    ⟨t 6,t 7,t 21,t 22⟩,
    ⟨t 8,t 9,t 23,t 24⟩,
    ⟨t 10,t 11,1,0⟩,
    ⟨t 12,h,1,0⟩,
    ⟨t 13,t 14,t 23,t 24⟩,
    ⟨t 15,t 16,1,0⟩,
    ⟨t 17,t 18,1,0⟩,
    ⟨t 19,t 20,t 21,t 22⟩]

def bottom (t : Vec 26) : ℝ := t 11+1

def top (t : Vec 26) : ℝ :=
  t 14 + ((-t 24)*(t 13-t 12) - (1-t 24+t 23)/2) / t 23

def Moving (t : Vec 26) (h : ℝ) : Prop := bottom t ≤ h ∧ h ≤ top t

def box (i : Fin 26) : Box := ⟨seed i - 1,seed i + 1⟩
def oneBox : Box := ⟨scale,scale⟩
def zeroBox : Box := ⟨0,0⟩
def slideBox : Box := ⟨-40000000000000000000000000000000000000000000000000000000000000000,-31000000000000000000000000000000000000000000000000000000000000000⟩

def chart : Fin 11 → TileBox :=
  ![⟨box 0,box 1,oneBox,zeroBox⟩,
    ⟨box 2,box 3,oneBox,zeroBox⟩,
    ⟨box 4,box 5,oneBox,zeroBox⟩,
    ⟨box 6,box 7,box 21,box 22⟩,
    ⟨box 8,box 9,box 23,box 24⟩,
    ⟨box 10,box 11,oneBox,zeroBox⟩,
    ⟨box 12,slideBox,oneBox,zeroBox⟩,
    ⟨box 13,box 14,box 23,box 24⟩,
    ⟨box 15,box 16,oneBox,zeroBox⟩,
    ⟨box 17,box 18,oneBox,zeroBox⟩,
    ⟨box 19,box 20,box 21,box 22⟩]

theorem coord {t : Vec 26} (he : Enclosed t) (i : Fin 26) : (box i).Has (scale*t i) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (he i)
  simp only [box,Box.Has,Int.cast_sub,Int.cast_add,Int.cast_one]
  constructor <;> linarith

theorem units {t : Vec 26} (he : Contacts t) (h : ℝ) (i : Fin 11) : (board t h i).Unit := by
  have h0 : (1:ℝ)^2+0^2 = 1 := by norm_num
  have ha : (t 21)^2+(t 22)^2 = 1 := sub_eq_zero.mp he.unitA
  have hb : (t 23)^2+(t 24)^2 = 1 := sub_eq_zero.mp he.unitB
  fin_cases i
  · exact h0
  · exact h0
  · exact h0
  · exact ha
  · exact hb
  · exact h0
  · exact h0
  · exact hb
  · exact h0
  · exact h0
  · exact ha

theorem range10 {t : Vec 26} (he : Enclosed t) :
    -6404334/10000000 ≤ t 10 ∧ t 10 ≤ -6404333/10000000 := by
  have h := abs_le.mp (he 10)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 10 - ((-64043332657254511253527791620699078951007942114814436500558560233:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 10 - ((-64043332657254511253527791620699078951007942114814436500558560233:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range11 {t : Vec 26} (he : Enclosed t) :
    -13975296/10000000 ≤ t 11 ∧ t 11 ≤ -13975295/10000000 := by
  have h := abs_le.mp (he 11)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 11 - ((-139752950966534991749529005484256274790762734360101477765586176904:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 11 - ((-139752950966534991749529005484256274790762734360101477765586176904:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range12 {t : Vec 26} (he : Enclosed t) :
    -5237706/10000000 ≤ t 12 ∧ t 12 ≤ -5237705/10000000 := by
  have h := abs_le.mp (he 12)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 12 - ((-52377053829924630743293838673559306805473945214278257248311876388:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 12 - ((-52377053829924630743293838673559306805473945214278257248311876388:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range13 {t : Vec 26} (he : Enclosed t) :
    2286404/10000000 ≤ t 13 ∧ t 13 ≤ 2286405/10000000 := by
  have h := abs_le.mp (he 13)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 13 - ((22864040713915392945567609932743930081570270410833108303236757173:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 13 - ((22864040713915392945567609932743930081570270410833108303236757173:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range14 {t : Vec 26} (he : Enclosed t) :
    6164569/10000000 ≤ t 14 ∧ t 14 ≤ 6164570/10000000 := by
  have h := abs_le.mp (he 14)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 14 - ((61645694022496812521067878244276831819572223174243099494001570925:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 14 - ((61645694022496812521067878244276831819572223174243099494001570925:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range23 {t : Vec 26} (he : Enclosed t) :
    9189814/10000000 ≤ t 23 ∧ t 23 ≤ 9189815/10000000 := by
  have h := abs_le.mp (he 23)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 23 - ((91898141071915945301872815018453424731478546385141181473375643699:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 23 - ((91898141071915945301872815018453424731478546385141181473375643699:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem range24 {t : Vec 26} (he : Enclosed t) :
    -3943009/10000000 ≤ t 24 ∧ t 24 ≤ -3943008/10000000 := by
  have h := abs_le.mp (he 24)
  change -1 ≤ (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 24 - ((-39430085816876377067681826742841623190597687827233171324621591157:ℤ):ℝ) ∧
    (100000000000000000000000000000000000000000000000000000000000000000:ℝ)*t 24 - ((-39430085816876377067681826742841623190597687827233171324621591157:ℤ):ℝ) ≤ 1 at h
  push_cast at h
  constructor <;> linarith

theorem bottom_range {t : Vec 26} (he : Enclosed t) :
    -40/100 < bottom t ∧ bottom t < -39/100 := by
  unfold bottom
  constructor <;> linarith [range11 he]

theorem top_range {t : Vec 26} (he : Enclosed t) :
    -32/100 < top t ∧ top t < -31/100 := by
  have hp : 0 < t 23 := by linarith [range23 he]
  have hx : 7524/10000 ≤ t 13-t 12 ∧ t 13-t 12 ≤ 7525/10000 := by
    constructor <;> linarith [range12 he,range13 he]
  have e : 0.295 ≤ (-t 24)*(t 13-t 12) ∧ (-t 24)*(t 13-t 12) ≤ 0.297 := by
    constructor <;> nlinarith [range24 he]
  unfold top
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ hp,← lt_sub_iff_add_lt',div_lt_iff₀ hp]
  constructor <;> nlinarith [range14 he,range23 he,range24 he]

theorem moving_nontrivial {t : Vec 26} (he : Enclosed t) : bottom t < top t := by
  linarith [bottom_range he,top_range he]

theorem good {t : Vec 26} {h : ℝ} (he : Enclosed t) (hm : Moving t h) (i : Fin 11) :
    (chart i).Good (board t h i) := by
  have hz : zeroBox.Has (scale*(0:ℝ)) := by simp [Box.Has,zeroBox]
  have ho : oneBox.Has (scale*(1:ℝ)) := by simp [Box.Has,oneBox]
  have hs : slideBox.Has (scale*h) := by
    norm_num [Box.Has,slideBox,scale]
    constructor <;> linarith [hm.1,hm.2,bottom_range he,top_range he]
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

theorem roof {t : Vec 26} {h : ℝ} (he : Enclosed t) (hm : Moving t h) :
    1 ≤ (-t 24)*(2*(t 13-t 12)-1)+t 23*(2*(t 14-h)-1) := by
  have hp : 0 < t 23 := by linarith [range23 he]
  have a := hm.2
  rw [top,← sub_le_iff_le_add',le_div_iff₀ hp] at a
  linarith only [a]

end
end ElevenRoot
