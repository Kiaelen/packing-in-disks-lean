module
public import ClearingAffine

@[expose] public section
/-! ## The sixteen unconditional rows in a common frame

The first two rows enclose the origin of the angles. The next two
bound the end sites. The remaining twelve enclose an affine combination
of angle and transverse coordinate on each intermediate site.
-/
namespace ElevenPilot.Clearing
open Real Twelve Pressure StarterPanel
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048

def fixed : ℕ → Row
  | 0 => Row.item 0 ⟨171124079,0,100000000⟩ 85562041000000
  | 1 => Row.item 0 ⟨-171124079,0,-100000000⟩ (-85562038000000)
  | 2 => Row.pair 0 6 ⟨171124079,0,100000000⟩ ⟨171124079,0,-100000000⟩ (-28088890000000)
  | 3 => Row.pair 0 6 ⟨400000000,0,100000000⟩ ⟨400000000,0,-100000000⟩ (-485840734000000)
  | 4 => Row.item 1 ⟨0,75049158,100000000⟩ (207694183000000)
  | 5 => Row.item 1 ⟨0,-75049158,-100000000⟩ (-195476874000000)
  | 6 => Row.item 2 ⟨0,75049158,100000000⟩ (132645026000000)
  | 7 => Row.item 2 ⟨0,-75049158,-100000000⟩ (-120427716000000)
  | 8 => Row.item 3 ⟨0,75049158,100000000⟩ (55850539000000)
  | 9 => Row.item 3 ⟨0,-75049158,-100000000⟩ (-47123887000000)
  | 10 => Row.item 4 ⟨0,78539816,100000000⟩ (-13962632000000)
  | 11 => Row.item 4 ⟨0,-78539816,-100000000⟩ (22689283000000)
  | 12 => Row.item 5 ⟨0,80285146,100000000⟩ (-90757119000000)
  | 13 => Row.item 5 ⟨0,-80285146,-100000000⟩ (101229099000000)
  | 14 => Row.item 6 ⟨0,83775804,100000000⟩ (-175930550000000)
  | 15 => Row.item 6 ⟨0,-83775804,-100000000⟩ (180709757000000)
  | _ => Row.zero

namespace FixedRows
variable {F : Sites}

private theorem rate_close :
    |171124079 - 100000000*rate| ≤ 1/10 := by
  rw [abs_le]
  norm_num [rate,tick,turnUnit]
  constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

private theorem approx {x : ℝ} (h : |x|≤2) :
    |(171124079 - 100000000*rate)*x| ≤ 1/5 := by
  rw [abs_mul]
  have a := mul_le_mul rate_close h (abs_nonneg _) (by norm_num)
  linarith only [a]

theorem clock (h : Outside F) : (fixed 0).Holds F ∧ (fixed 1).Holds F := by
  have u : (F 0).a ≤ 658/1000 := h.t.X
  have v := approx (show |(F 0).a+1/2| ≤ 2 by
    rw [abs_le]
    constructor <;> linarith only [h.tx,u])
  rw [abs_le] at v
  constructor <;> rw [fixed,Row.Holds,Row.item_value] <;>
    norm_num [Weight.value,Short.localX,rot,origin] <;> linarith only [v]

theorem prices (h : Outside F) : (fixed 2).Holds F ∧ (fixed 3).Holds F := by
  have u : (F 0).a ≤ 658/1000 := h.t.X
  have v := approx (show |2-(F 0).a-(F 6).a| ≤ 2 by
    rw [abs_le]
    constructor <;> linarith only [h.tx,u,h.seven.x,h.seven.X])
  rw [abs_le] at v
  constructor <;> rw [fixed,Row.Holds,Row.pair_value] <;>
    norm_num [Weight.value,Short.localX,rot] <;> linarith only [v,h.prices,pi_lt_d20]

private theorem pair (i : Index) (a b u : ℤ)
    {l r s : ℤ} (hy : |(F i).b| ≤ 2)
    (hl : tick l ≤ (F i).θ-origin F+tick s*(F i).b)
    (hr : (F i).θ-origin F+tick s*(F i).b ≤ tick r)
    (ha : 2 ≤ (a:ℝ)+100000000*tick l)
    (hb : 2 ≤ (b:ℝ)-100000000*tick r)
    (hu : |(u:ℝ)-100000000*tick s| ≤ 1) :
    (Row.item i ⟨0,u,100000000⟩ (a*1000000)).Holds F ∧
    (Row.item i ⟨0,-u,-100000000⟩ (b*1000000)).Holds F := by
  have hh := mul_le_mul hu hy (abs_nonneg _) (by norm_num)
  rw [←abs_mul,abs_le] at hh
  constructor <;> rw [Row.Holds,Row.item_value] <;>
    norm_num [Weight.value,Short.localY,rot] <;> linarith only [hh,hl,hr,ha,hb]

theorem stage1 (h : Outside F) : (fixed 4).Holds F ∧ (fixed 5).Holds F := by
  have yl := h.first.y
  have yh := h.first.Y
  refine pair (F:=F) 1 (207694183) (-195476874) 75049158 (l:=-121856) (r:=-114688) (s:=44032)
    ?_ h.first.lower h.first.upper ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem stage2 (h : Outside F) : (fixed 6).Holds F ∧ (fixed 7).Holds F := by
  have yl := h.three.y
  have yh := h.three.Y
  norm_num [Rim.Track.fence] at yl yh
  refine pair (F:=F) 2 (132645026) (-120427716) 75049158 (l:=-77824) (r:=-70656) (s:=44032)
    ?_ h.three.lower h.three.upper ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem stage3 (h : Outside F) : (fixed 8).Holds F ∧ (fixed 9).Holds F := by
  have yl := h.four.y
  have yh := h.four.Y
  norm_num [Rim.Track.fence] at yl yh
  refine pair (F:=F) 3 (55850539) (-47123887) 75049158 (l:=-32768) (r:=-27648) (s:=44032)
    ?_ h.four.lower h.four.upper ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem stage4 (h : Outside F) : (fixed 10).Holds F ∧ (fixed 11).Holds F := by
  have yl := h.fifth.y
  have yh := h.fifth.Y
  refine pair (F:=F) 4 (-13962632) (22689283) 78539816 (l:=8192) (r:=13312) (s:=46080)
    ?_ h.fifth.enter h.fifth.exit ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem stage5 (h : Outside F) : (fixed 12).Holds F ∧ (fixed 13).Holds F := by
  have yl := h.six.y
  have yh := h.six.Y
  norm_num [Rim.Track.fence] at yl yh
  refine pair (F:=F) 5 (-90757119) (101229099) 80285146 (l:=53248) (r:=59392) (s:=47104)
    ?_ h.six.lower h.six.upper ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

theorem stage6 (h : Outside F) : (fixed 14).Holds F ∧ (fixed 15).Holds F := by
  have yl := h.seven.y
  have yh := h.seven.Y
  refine pair (F:=F) 6 (-175930550) (180709757) 83775804 (l:=103220) (r:=106024) (s:=49152)
    ?_ h.seven.lower (h.seven.upper (h.wall 6)) ?_ ?_ ?_
  · rw [abs_le]
    constructor <;> linarith only [yl,yh]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · norm_num [tick,turnUnit]
    linarith only [pi_gt_d20,pi_lt_d20]
  · rw [abs_le]
    norm_num [tick,turnUnit]
    constructor <;> linarith only [pi_gt_d20,pi_lt_d20]

end FixedRows

theorem fixed_holds {F : Sites} (h : Outside F) (k : ℕ) : (fixed k).Holds F := by
  by_cases small : k<16
  · interval_cases k
    · exact (FixedRows.clock h).1
    · exact (FixedRows.clock h).2
    · exact (FixedRows.prices h).1
    · exact (FixedRows.prices h).2
    · exact (FixedRows.stage1 h).1
    · exact (FixedRows.stage1 h).2
    · exact (FixedRows.stage2 h).1
    · exact (FixedRows.stage2 h).2
    · exact (FixedRows.stage3 h).1
    · exact (FixedRows.stage3 h).2
    · exact (FixedRows.stage4 h).1
    · exact (FixedRows.stage4 h).2
    · exact (FixedRows.stage5 h).1
    · exact (FixedRows.stage5 h).2
    · exact (FixedRows.stage6 h).1
    · exact (FixedRows.stage6 h).2
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
    rw [Nat.add_comm]
    change Row.zero.Holds F
    rw [Row.Holds,Row.zero_value]

end
end ElevenPilot.Clearing
