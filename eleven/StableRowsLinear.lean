module
public import StableRowsTools
@[expose] public section

/-!
## The 33 linear inequalities at perturbed radius

Only the ten wall inequalities incur a radius surcharge. The remaining
23 use the separating projections from the non-overlap hypotheses.
Generated from the corresponding contact tests by stable_rows.py.
-/
namespace LocalEleven
open Quadratic ElevenRoot SquareGrid
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Deviation

variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem row0 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 0) (vecMove ds) := by
  have eq : (board t h 0).cx true false ^ 2 + (board t h 0).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 0,t 1,1,0⟩:Tile).cx true false ^ 2 + (⟨t 0,t 1,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall1]
  have c := wall_row (i:=(-79049178468)) (j:=(39914378905)) (g:=(-19567399781)) (control z.chart.valid z.chart.height z.chart.axis lim 0) (z.unit 0) (z.good 0)
    z.upper z.positive (z.pack.2.2.1 0) true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((-79049178468:ℤ):ℝ)*(ds 0).dx + (((39914378905:ℤ):ℝ)*(ds 0).dy + (((-19567399781:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row1 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 1) (vecMove ds) := by
  have eq : (board t h 2).cx true true ^ 2 + (board t h 2).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 4,t 5,1,0⟩:Tile).cx true true ^ 2 + (⟨t 4,t 5,1,0⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall2]
  have c := wall_row (i:=(-78962479959)) (j:=(-40085621095)) (g:=(19438429432)) (control z.chart.valid z.chart.height z.chart.axis lim 2) (z.unit 2) (z.good 2)
    z.upper z.positive (z.pack.2.2.1 2) true true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((-78962479959:ℤ):ℝ)*(ds 2).dx + (((-40085621095:ℤ):ℝ)*(ds 2).dy + (((19438429432:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row2 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 2) (vecMove ds) := by
  have eq : (board t h 3).cx false false ^ 2 + (board t h 3).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false false ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall3]
  have c := wall_row (i:=(85541535586)) (j:=(-22903623062)) (g:=(33133311546)) (control z.chart.valid z.chart.height z.chart.axis lim 3) (z.unit 3) (z.good 3)
    z.upper z.positive (z.pack.2.2.1 3) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((85541535586:ℤ):ℝ)*(ds 3).dx + (((-22903623062:ℤ):ℝ)*(ds 3).dy + (((33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row3 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 3) (vecMove ds) := by
  have eq : (board t h 3).cx false true ^ 2 + (board t h 3).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall4]
  have c := wall_row (i:=(66736732138)) (j:=(-58207721511)) (g:=(-33133311546)) (control z.chart.valid z.chart.height z.chart.axis lim 3) (z.unit 3) (z.good 3)
    z.upper z.positive (z.pack.2.2.1 3) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((66736732138:ℤ):ℝ)*(ds 3).dx + (((-58207721511:ℤ):ℝ)*(ds 3).dy + (((-33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row4 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 4) (vecMove ds) := by
  have eq : (board t h 4).cx false true ^ 2 + (board t h 4).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx false true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall5]
  have c := wall_row (i:=(-15635375302)) (j:=(-87163440151)) (g:=(33133311546)) (control z.chart.valid z.chart.height z.chart.axis lim 4) (z.unit 4) (z.good 4)
    z.upper z.positive (z.pack.2.2.1 4) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-15635375302:ℤ):ℝ)*(ds 4).dx + (((-87163440151:ℤ):ℝ)*(ds 4).dy + (((33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row5 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 5) (vecMove ds) := by
  have eq : (board t h 4).cx true true ^ 2 + (board t h 4).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx true true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall6]
  have c := wall_row (i:=(-52394631731)) (j:=(-71391405825)) (g:=(-33133311546)) (control z.chart.valid z.chart.height z.chart.axis lim 4) (z.unit 4) (z.good 4)
    z.upper z.positive (z.pack.2.2.1 4) true true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-52394631731:ℤ):ℝ)*(ds 4).dx + (((-71391405825:ℤ):ℝ)*(ds 4).dy + (((-33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row6 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 6) (vecMove ds) := by
  have eq : (board t h 5).cx false false ^ 2 + (board t h 5).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 10,t 11,1,0⟩:Tile).cx false false ^ 2 + (⟨t 10,t 11,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall7]
  have c := wall_row (i:=(45617333063)) (j:=(75901180387)) (g:=(-15141923662)) (control z.chart.valid z.chart.height z.chart.axis lim 5) (z.unit 5) (z.good 5)
    z.upper z.positive (z.pack.2.2.1 5) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((45617333063:ℤ):ℝ)*(ds 5).dx + (((75901180387:ℤ):ℝ)*(ds 5).dy + (((-15141923662:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row7 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 7) (vecMove ds) := by
  have eq : (board t h 8).cx true false ^ 2 + (board t h 8).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 15,t 16,1,0⟩:Tile).cx true false ^ 2 + (⟨t 15,t 16,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall8]
  have c := wall_row (i:=(-34382666937)) (j:=(81607367769)) (g:=(23612350416)) (control z.chart.valid z.chart.height z.chart.axis lim 8) (z.unit 8) (z.good 8)
    z.upper z.positive (z.pack.2.2.1 8) true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((-34382666937:ℤ):ℝ)*(ds 8).dx + (((81607367769:ℤ):ℝ)*(ds 8).dy + (((23612350416:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row8 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 8) (vecMove ds) := by
  have eq : (board t h 9).cx false false ^ 2 + (board t h 9).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 17,t 18,1,0⟩:Tile).cx false false ^ 2 + (⟨t 17,t 18,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall9]
  have c := wall_row (i:=(80950821532)) (j:=(35901180387)) (g:=(22524820573)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (z.unit 9) (z.good 9)
    z.upper z.positive (z.pack.2.2.1 9) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((80950821532:ℤ):ℝ)*(ds 9).dx + (((35901180387:ℤ):ℝ)*(ds 9).dy + (((22524820573:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row9 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ Cone.dot (A 9) (vecMove ds) := by
  have eq : (board t h 10).cx false true ^ 2 + (board t h 10).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 19,t 20,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall10]
  have c := wall_row (i:=(29276783648)) (j:=(-83575117105)) (g:=(-2565051281)) (control z.chart.valid z.chart.height z.chart.axis lim 10) (z.unit 10) (z.good 10)
    z.upper z.positive (z.pack.2.2.1 10) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((29276783648:ℤ):ℝ)*(ds 10).dx + (((-83575117105:ℤ):ℝ)*(ds 10).dy + (((-2565051281:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row10 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 10) (vecMove ds) := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(-8753506116)) (l:=(9600000547)) (control z.chart.valid z.chart.height z.chart.axis lim 1) (control z.chart.valid z.chart.height z.chart.axis lim 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-9778595) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((9600000547:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-8753506116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row11 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 11) (vecMove ds) := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(9599999884)) (l:=(-8753505453)) (control z.chart.valid z.chart.height z.chart.axis lim 1) (control z.chart.valid z.chart.height z.chart.axis lim 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-601842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((-8753505453:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((9599999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row12 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 12) (vecMove ds) := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(-9556649980)) (l:=(9599999234)) (control z.chart.valid z.chart.height z.chart.axis lim 2) (control z.chart.valid z.chart.height z.chart.axis lim 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (9962295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((9599999234:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((-9556649980:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row13 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 13) (vecMove ds) := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(9600000020)) (l:=(-9556650766)) (control z.chart.valid z.chart.height z.chart.axis lim 2) (control z.chart.valid z.chart.height z.chart.axis lim 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (19540620) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((-9556650766:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((9600000020:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row14 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 14) (vecMove ds) := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(-9599999884)) (l:=(0)) (control z.chart.valid z.chart.height z.chart.axis lim 1) (control z.chart.valid z.chart.height z.chart.axis lim 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (601842) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-9599999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row15 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 15) (vecMove ds) := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(3796316116)) (l:=(0)) (control z.chart.valid z.chart.height z.chart.axis lim 1) (control z.chart.valid z.chart.height z.chart.axis lim 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (7300000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((3796316116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row16 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 16) (vecMove ds) := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_row (i:=(7886017163)) (j:=(18379628214)) (g:=(-9600000333)) (l:=(8940936000)) (control z.chart.valid z.chart.height z.chart.axis lim 7) (control z.chart.valid z.chart.height z.chart.axis lim 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (-4470468) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((8940936000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((-9600000333:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row17 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 17) (vecMove ds) := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_row (i:=(7886017163)) (j:=(18379628214)) (g:=(8940935667)) (l:=(-9600000000)) (control z.chart.valid z.chart.height z.chart.axis lim 7) (control z.chart.valid z.chart.height z.chart.axis lim 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (4800000) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((-9600000000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((8940935667:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row18 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 18) (vecMove ds) := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_row (i:=(0)) (j:=(20000000000)) (g:=(-9600000531)) (l:=(7266744766)) (control z.chart.valid z.chart.height z.chart.axis lim 8) (control z.chart.valid z.chart.height z.chart.axis lim 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (-8395667) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((7266744766:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((-9600000531:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row19 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 19) (vecMove ds) := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_row (i:=(0)) (j:=(20000000000)) (g:=(7266743469)) (l:=(-9599999234)) (control z.chart.valid z.chart.height z.chart.axis lim 8) (control z.chart.valid z.chart.height z.chart.axis lim 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (37705) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((-9599999234:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((7266743469:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row20 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 20) (vecMove ds) := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(-9599999884)) (l:=(6746906193)) (control z.chart.valid z.chart.height z.chart.axis lim 8) (control z.chart.valid z.chart.height z.chart.axis lim 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (10601842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((6746906193:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((-9599999884:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row21 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 21) (vecMove ds) := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(6746906116)) (l:=(-9599999807)) (control z.chart.valid z.chart.height z.chart.axis lim 8) (control z.chart.valid z.chart.height z.chart.axis lim 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (18775295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((-9599999807:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((6746906116:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row22 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 22) (vecMove ds) := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(8066744766)) (l:=(9599999469)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (control z.chart.valid z.chart.height z.chart.axis lim 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-11204333) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((9599999469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((8066744766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row23 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 23) (vecMove ds) := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(9600000766)) (l:=(8066743469)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (control z.chart.valid z.chart.height z.chart.axis lim 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-10437705) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((8066743469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((9600000766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row24 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 24) (vecMove ds) := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(-6649409807)) (l:=(0)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (control z.chart.valid z.chart.height z.chart.axis lim 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-7300000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((-6649409807:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row25 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 25) (vecMove ds) := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(7550590193)) (l:=(0)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (control z.chart.valid z.chart.height z.chart.axis lim 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-200000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((7550590193:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row26 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 26) (vecMove ds) := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_row (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-9600000719)) (l:=(-968259546)) (control z.chart.valid z.chart.height z.chart.axis lim 10) (control z.chart.valid z.chart.height z.chart.axis lim 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-16082526) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-968259546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-9600000719:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row27 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 27) (vecMove ds) := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_row (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-968260719)) (l:=(-9599999546)) (control z.chart.valid z.chart.height z.chart.axis lim 10) (control z.chart.valid z.chart.height z.chart.axis lim 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-11766656) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-9599999546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-968260719:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row28 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 28) (vecMove ds) := by
  have eq : (board t h 4).normalX false true*((board t h 2).cx false true-2*(board t h 4).x)+(board t h 4).normalY false true*((board t h 2).cy false true-2*(board t h 4).y) = 1 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).normalX false true*((⟨t 4,t 5,1,0⟩:Tile).cx false true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).x)+(⟨t 8,t 9,t 23,t 24⟩:Tile).normalY false true*((⟨t 4,t 5,1,0⟩:Tile).cy false true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted1]
  have c := tilted_row (i:=(18379628214)) (j:=(-7886017163)) (g:=(-7032871593)) (l:=(-5246805526)) (control z.chart.valid z.chart.height z.chart.axis lim 4) (control z.chart.valid z.chart.height z.chart.axis lim 2)
    (z.unit 4) (z.unit 2) (z.good 4) (z.good 2)
    (z.pack.2.2.2 4 2 (by decide)) false true false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((18379628214:ℤ):ℝ)*(ds 2).dx + (((-7886017163:ℤ):ℝ)*(ds 2).dy + (((-5246805526:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-18379628214:ℤ):ℝ)*(ds 4).dx + (((7886017163:ℤ):ℝ)*(ds 4).dy + (((-7032871593:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row29 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 29) (vecMove ds) := by
  have eq : (board t h 1).normalX true true*((board t h 7).cx true false-2*(board t h 1).x)+(board t h 1).normalY true true*((board t h 7).cy true false-2*(board t h 1).y) = 1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX true true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cx true false-2*(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY true true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cy true false-2*(⟨t 2,t 3,1,0⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted2]
  have c := tilted_row (i:=(0)) (j:=(20000000000)) (g:=(-295024434)) (l:=(5246805526)) (control z.chart.valid z.chart.height z.chart.axis lim 1) (control z.chart.valid z.chart.height z.chart.axis lim 7)
    (z.unit 1) (z.unit 7) (z.good 1) (z.good 7)
    (z.pack.2.2.2 1 7 (by decide)) true true true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((-20000000000:ℤ):ℝ)*(ds 1).dy + (((-295024434:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((20000000000:ℤ):ℝ)*(ds 7).dy + (((5246805526:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row30 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 30) (vecMove ds) := by
  have eq : (board t h 9).normalX true true*((board t h 3).cx true false-2*(board t h 9).x)+(board t h 9).normalY true true*((board t h 3).cy true false-2*(board t h 9).y) = 1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true true*((⟨t 6,t 7,t 21,t 22⟩:Tile).cx true false-2*(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true true*((⟨t 6,t 7,t 21,t 22⟩:Tile).cy true false-2*(⟨t 17,t 18,1,0⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted3]
  have c := tilted_row (i:=(0)) (j:=(20000000000)) (g:=(-5356692197)) (l:=(4124823750)) (control z.chart.valid z.chart.height z.chart.axis lim 9) (control z.chart.valid z.chart.height z.chart.axis lim 3)
    (z.unit 9) (z.unit 3) (z.good 9) (z.good 3)
    (z.pack.2.2.2 9 3 (by decide)) true true true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((20000000000:ℤ):ℝ)*(ds 3).dy + (((4124823750:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((-20000000000:ℤ):ℝ)*(ds 9).dy + (((-5356692197:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row31 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 31) (vecMove ds) := by
  have eq : (board t h 4).normalX false false*((board t h 10).cx true true-2*(board t h 4).x)+(board t h 4).normalY false false*((board t h 10).cy true true-2*(board t h 4).y) = 1 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).normalX false false*((⟨t 19,t 20,t 21,t 22⟩:Tile).cx true true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).x)+(⟨t 8,t 9,t 23,t 24⟩:Tile).normalY false false*((⟨t 19,t 20,t 21,t 22⟩:Tile).cy true true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted4]
  have c := tilted_row (i:=(-18379628214)) (j:=(7886017163)) (g:=(2183666739)) (l:=(9124432962)) (control z.chart.valid z.chart.height z.chart.axis lim 4) (control z.chart.valid z.chart.height z.chart.axis lim 10)
    (z.unit 4) (z.unit 10) (z.good 4) (z.good 10)
    (z.pack.2.2.2 4 10 (by decide)) false false true true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((18379628214:ℤ):ℝ)*(ds 4).dx + (((-7886017163:ℤ):ℝ)*(ds 4).dy + (((2183666739:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((-18379628214:ℤ):ℝ)*(ds 10).dx + (((7886017163:ℤ):ℝ)*(ds 10).dy + (((9124432962:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row32 (z : Stage t h ds r) (lim : size ds ≤ 1/10000) : -(400000000000*(size ds)^2 + 6*size ds) ≤ Cone.dot (A 32) (vecMove ds) := by
  have eq : (board t h 10).normalX false true*((board t h 7).cx false true-2*(board t h 10).x)+(board t h 10).normalY false true*((board t h 7).cy false true-2*(board t h 10).y) = 1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX false true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cx false true-2*(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY false true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cy false true-2*(⟨t 19,t 20,t 21,t 22⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted5]
  have c := tilted_row (i:=(17652049224)) (j:=(-9402401724)) (g:=(2155930174)) (l:=(-9124432962)) (control z.chart.valid z.chart.height z.chart.axis lim 10) (control z.chart.valid z.chart.height z.chart.axis lim 7)
    (z.unit 10) (z.unit 7) (z.good 10) (z.good 7)
    (z.pack.2.2.2 10 7 (by decide)) false true false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(400000000000*(size ds)^2 + 6*size ds) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((17652049224:ℤ):ℝ)*(ds 7).dx + (((-9402401724:ℤ):ℝ)*(ds 7).dy + (((-9124432962:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((-17652049224:ℤ):ℝ)*(ds 10).dx + (((9402401724:ℤ):ℝ)*(ds 10).dy + (((2155930174:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem raw (z : Stage t h ds r) (lim : size ds ≤ 1/10000) :
    ∀ i : Fin 33, -(400000000000*(size ds)^2 + 6*size ds) -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ Cone.dot (A i) (vecMove ds) := by
  intro i
  fin_cases i
  · exact row0 z lim
  · exact row1 z lim
  · exact row2 z lim
  · exact row3 z lim
  · exact row4 z lim
  · exact row5 z lim
  · exact row6 z lim
  · exact row7 z lim
  · exact row8 z lim
  · exact row9 z lim
  · exact le_trans (le_of_eq (sub_zero _)) (row10 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row11 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row12 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row13 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row14 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row15 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row16 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row17 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row18 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row19 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row20 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row21 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row22 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row23 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row24 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row25 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row26 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row27 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row28 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row29 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row30 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row31 z lim)
  · exact le_trans (le_of_eq (sub_zero _)) (row32 z lim)

end Deviation
end
end LocalEleven
