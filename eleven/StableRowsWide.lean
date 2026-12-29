module
public import StableRowsTools
@[expose] public section

/-!
## The 33 quadratic inequalities at perturbed radius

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

theorem wideRow0 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 0 := by
  have eq : (board t h 0).cx true false ^ 2 + (board t h 0).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 0,t 1,1,0⟩:Tile).cx true false ^ 2 + (⟨t 0,t 1,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall1]
  have c := wall_wide (c:=(-19000000000)) (h:=(-19000000000)) (z:=(20320889343)) (i:=(-79049178468)) (j:=(39914378905)) (g:=(-19567399781)) (z.bd 0) (z.unit 0) (z.good 0)
    z.upper z.positive (z.pack.2.2.1 0) true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((-79049178468:ℤ):ℝ)*(ds 0).dx + (((39914378905:ℤ):ℝ)*(ds 0).dy + (((-19567399781:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).dx + (((-19000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).dy + (((-19000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((-19000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((20320889343:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow1 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 1 := by
  have eq : (board t h 2).cx true true ^ 2 + (board t h 2).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 4,t 5,1,0⟩:Tile).cx true true ^ 2 + (⟨t 4,t 5,1,0⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall2]
  have c := wall_wide (c:=(19000000000)) (h:=(-19000000000)) (z:=(20342025263)) (i:=(-78962479959)) (j:=(-40085621095)) (g:=(19438429432)) (z.bd 2) (z.unit 2) (z.good 2)
    z.upper z.positive (z.pack.2.2.1 2) true true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((-78962479959:ℤ):ℝ)*(ds 2).dx + (((-40085621095:ℤ):ℝ)*(ds 2).dy + (((19438429432:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).dx + (((-19000000000:ℤ):ℝ)*(ds 2).dy*(ds 2).dy + (((19000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).s + (((-19000000000:ℤ):ℝ)*(ds 2).dy*(ds 2).s + (((20342025263:ℤ):ℝ)*(ds 2).s*(ds 2).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow2 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 2 := by
  have eq : (board t h 3).cx false false ^ 2 + (board t h 3).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false false ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall3]
  have c := wall_wide (c:=(-7837165125)) (h:=(25701728401)) (z:=(17146655773)) (i:=(85541535586)) (j:=(-22903623062)) (g:=(33133311546)) (z.bd 3) (z.unit 3) (z.good 3)
    z.upper z.positive (z.pack.2.2.1 3) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((85541535586:ℤ):ℝ)*(ds 3).dx + (((-22903623062:ℤ):ℝ)*(ds 3).dy + (((33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 3).dx*(ds 3).dx + (((-19000000000:ℤ):ℝ)*(ds 3).dy*(ds 3).dy + (((-7837165125:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((25701728401:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((17146655773:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow3 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 3 := by
  have eq : (board t h 3).cx false true ^ 2 + (board t h 3).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall4]
  have c := wall_wide (c:=(25701728401)) (h:=(7837165125)) (z:=(17146655773)) (i:=(66736732138)) (j:=(-58207721511)) (g:=(-33133311546)) (z.bd 3) (z.unit 3) (z.good 3)
    z.upper z.positive (z.pack.2.2.1 3) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((66736732138:ℤ):ℝ)*(ds 3).dx + (((-58207721511:ℤ):ℝ)*(ds 3).dy + (((-33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 3).dx*(ds 3).dx + (((-19000000000:ℤ):ℝ)*(ds 3).dy*(ds 3).dy + (((25701728401:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((7837165125:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((17146655773:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow4 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 4 := by
  have eq : (board t h 4).cx false true ^ 2 + (board t h 4).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx false true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall5]
  have c := wall_wide (c:=(24952363109)) (h:=(9968930498)) (z:=(17146655773)) (i:=(-15635375302)) (j:=(-87163440151)) (g:=(33133311546)) (z.bd 4) (z.unit 4) (z.good 4)
    z.upper z.positive (z.pack.2.2.1 4) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-15635375302:ℤ):ℝ)*(ds 4).dx + (((-87163440151:ℤ):ℝ)*(ds 4).dy + (((33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 4).dx*(ds 4).dx + (((-19000000000:ℤ):ℝ)*(ds 4).dy*(ds 4).dy + (((24952363109:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((9968930498:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((17146655773:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow5 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 5 := by
  have eq : (board t h 4).cx true true ^ 2 + (board t h 4).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx true true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall6]
  have c := wall_wide (c:=(9968930498)) (h:=(-24952363109)) (z:=(17146655773)) (i:=(-52394631731)) (j:=(-71391405825)) (g:=(-33133311546)) (z.bd 4) (z.unit 4) (z.good 4)
    z.upper z.positive (z.pack.2.2.1 4) true true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-52394631731:ℤ):ℝ)*(ds 4).dx + (((-71391405825:ℤ):ℝ)*(ds 4).dy + (((-33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 4).dx*(ds 4).dx + (((-19000000000:ℤ):ℝ)*(ds 4).dy*(ds 4).dy + (((9968930498:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((-24952363109:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((17146655773:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow6 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 6 := by
  have eq : (board t h 5).cx false false ^ 2 + (board t h 5).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 10,t 11,1,0⟩:Tile).cx false false ^ 2 + (⟨t 10,t 11,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall7]
  have c := wall_wide (c:=(-19000000000)) (h:=(19000000000)) (z:=(20959628362)) (i:=(45617333063)) (j:=(75901180387)) (g:=(-15141923662)) (z.bd 5) (z.unit 5) (z.good 5)
    z.upper z.positive (z.pack.2.2.1 5) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((45617333063:ℤ):ℝ)*(ds 5).dx + (((75901180387:ℤ):ℝ)*(ds 5).dy + (((-15141923662:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).dx + (((-19000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).dy + (((-19000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((19000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((20959628362:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow7 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 7 := by
  have eq : (board t h 8).cx true false ^ 2 + (board t h 8).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 15,t 16,1,0⟩:Tile).cx true false ^ 2 + (⟨t 15,t 16,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall8]
  have c := wall_wide (c:=(-19000000000)) (h:=(-19000000000)) (z:=(19577508676)) (i:=(-34382666937)) (j:=(81607367769)) (g:=(23612350416)) (z.bd 8) (z.unit 8) (z.good 8)
    z.upper z.positive (z.pack.2.2.1 8) true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((-34382666937:ℤ):ℝ)*(ds 8).dx + (((81607367769:ℤ):ℝ)*(ds 8).dy + (((23612350416:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).dx + (((-19000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).dy + (((-19000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((-19000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((19577508676:ℤ):ℝ)*(ds 8).s*(ds 8).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow8 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 8 := by
  have eq : (board t h 9).cx false false ^ 2 + (board t h 9).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 17,t 18,1,0⟩:Tile).cx false false ^ 2 + (⟨t 17,t 18,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall9]
  have c := wall_wide (c:=(-19000000000)) (h:=(19000000000)) (z:=(19793000480)) (i:=(80950821532)) (j:=(35901180387)) (g:=(22524820573)) (z.bd 9) (z.unit 9) (z.good 9)
    z.upper z.positive (z.pack.2.2.1 9) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((80950821532:ℤ):ℝ)*(ds 9).dx + (((35901180387:ℤ):ℝ)*(ds 9).dy + (((22524820573:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).dx + (((-19000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).dy + (((-19000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((19000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((19793000480:ℤ):ℝ)*(ds 9).s*(ds 9).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow9 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ W.gap (vecMove ds) 9 := by
  have eq : (board t h 10).cx false true ^ 2 + (board t h 10).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 19,t 20,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall10]
  have c := wall_wide (c:=(25701728401)) (h:=(7837165125)) (z:=(21862525641)) (i:=(29276783648)) (j:=(-83575117105)) (g:=(-2565051281)) (z.bd 10) (z.unit 10) (z.good 10)
    z.upper z.positive (z.pack.2.2.1 10) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds - 20000000000*(r^2-(t 25)^2) ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((29276783648:ℤ):ℝ)*(ds 10).dx + (((-83575117105:ℤ):ℝ)*(ds 10).dy + (((-2565051281:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 10).dx*(ds 10).dx + (((-19000000000:ℤ):ℝ)*(ds 10).dy*(ds 10).dy + (((25701728401:ℤ):ℝ)*(ds 10).dx*(ds 10).s + (((7837165125:ℤ):ℝ)*(ds 10).dy*(ds 10).s + (((21862525641:ℤ):ℝ)*(ds 10).s*(ds 10).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow10 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 10 := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_wide (i:=(20000000000)) (j:=(0)) (g:=(-8193506116)) (l:=(9040000547)) (z.bd 1) (z.bd 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-9498595) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((9040000547:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-8193506116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((-20000000000:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((0:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow11 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 11 := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_wide (i:=(20000000000)) (j:=(0)) (g:=(9039999884)) (l:=(-8193505453)) (z.bd 1) (z.bd 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-881842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((-8193505453:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((9039999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((-20000000000:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((0:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow12 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 12 := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_wide (i:=(0)) (j:=(-20000000000)) (g:=(-8996649980)) (l:=(9039999234)) (z.bd 2) (z.bd 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (10242295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((9039999234:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((-8996649980:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-20000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).s + (((0:ℤ):ℝ)*(ds 2).dy*(ds 2).s + (((20000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((0:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((-4840000000:ℤ):ℝ)*(ds 2).s*(ds 2).s + (((-4840000000:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow13 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 13 := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_wide (i:=(0)) (j:=(-20000000000)) (g:=(9040000020)) (l:=(-8996650766)) (z.bd 2) (z.bd 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (19260620) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((-8996650766:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((9040000020:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-20000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).s + (((0:ℤ):ℝ)*(ds 2).dy*(ds 2).s + (((20000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((0:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((-4840000000:ℤ):ℝ)*(ds 2).s*(ds 2).s + (((-4840000000:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow14 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 14 := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_wide (i:=(-20000000000)) (j:=(0)) (g:=(-9039999884)) (l:=(0)) (z.bd 1) (z.bd 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (881842) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-9039999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((20000000000:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + 0)))
  unfold roundedBase at c
  rw [z.fix] at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow15 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 15 := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_wide (i:=(-20000000000)) (j:=(0)) (g:=(3236316116)) (l:=(0)) (z.bd 1) (z.bd 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (7020000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((3236316116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((20000000000:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + 0)))
  unfold roundedBase at c
  rw [z.fix] at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow16 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 16 := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_wide (i:=(7886017163)) (j:=(18379628214)) (g:=(-8800000333)) (l:=(8140936000)) (z.bd 7) (z.bd 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (-4070468) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((8140936000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((-8800000333:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((18379628214:ℤ):ℝ)*(ds 7).dx*(ds 7).s + (((-7886017163:ℤ):ℝ)*(ds 7).dy*(ds 7).s + (((-18379628214:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((7886017163:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((-4840000000:ℤ):ℝ)*(ds 7).s*(ds 7).s + (((-4840000000:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow17 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 17 := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_wide (i:=(7886017163)) (j:=(18379628214)) (g:=(8140935667)) (l:=(-8800000000)) (z.bd 7) (z.bd 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (4400000) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((-8800000000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((8140935667:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((18379628214:ℤ):ℝ)*(ds 7).dx*(ds 7).s + (((-7886017163:ℤ):ℝ)*(ds 7).dy*(ds 7).s + (((-18379628214:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((7886017163:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((-4840000000:ℤ):ℝ)*(ds 7).s*(ds 7).s + (((-4840000000:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow18 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 18 := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_wide (i:=(0)) (j:=(20000000000)) (g:=(-9040000531)) (l:=(6706744766)) (z.bd 8) (z.bd 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (-8115667) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((6706744766:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((-9040000531:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((20000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((0:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((0:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 8).s*(ds 8).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow19 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 19 := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_wide (i:=(0)) (j:=(20000000000)) (g:=(6706743469)) (l:=(-9039999234)) (z.bd 8) (z.bd 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (-242295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((-9039999234:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((6706743469:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((20000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((0:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((0:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((-4840000000:ℤ):ℝ)*(ds 8).s*(ds 8).s + (((-4840000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow20 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 20 := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_wide (i:=(-20000000000)) (j:=(0)) (g:=(-9039999884)) (l:=(6186906193)) (z.bd 8) (z.bd 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (10881842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((6186906193:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((-9039999884:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((20000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((0:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((-4840000000:ℤ):ℝ)*(ds 8).s*(ds 8).s + (((-4840000000:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow21 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 21 := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_wide (i:=(-20000000000)) (j:=(0)) (g:=(6186906116)) (l:=(-9039999807)) (z.bd 8) (z.bd 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (18495295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((-9039999807:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((6186906116:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((20000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((0:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((-4840000000:ℤ):ℝ)*(ds 8).s*(ds 8).s + (((-4840000000:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow22 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 22 := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_wide (i:=(0)) (j:=(-20000000000)) (g:=(8626744766)) (l:=(9039999469)) (z.bd 9) (z.bd 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-10924333) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((9039999469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((8626744766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-20000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((0:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((20000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((0:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((-4840000000:ℤ):ℝ)*(ds 9).s*(ds 9).s + (((-4840000000:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow23 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 23 := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_wide (i:=(0)) (j:=(-20000000000)) (g:=(9040000766)) (l:=(8626743469)) (z.bd 9) (z.bd 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-10717705) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((8626743469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((9040000766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-20000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((0:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((20000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((0:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((-4840000000:ℤ):ℝ)*(ds 9).s*(ds 9).s + (((-4840000000:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow24 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 24 := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_wide (i:=(20000000000)) (j:=(0)) (g:=(-6089409807)) (l:=(0)) (z.bd 9) (z.bd 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-7020000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((-6089409807:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((-20000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((-4840000000:ℤ):ℝ)*(ds 9).s*(ds 9).s + 0)))
  unfold roundedBase at c
  rw [z.fix] at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow25 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 25 := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_wide (i:=(20000000000)) (j:=(0)) (g:=(6990590193)) (l:=(0)) (z.bd 9) (z.bd 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-480000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((6990590193:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((0:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((-20000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((-4840000000:ℤ):ℝ)*(ds 9).s*(ds 9).s + 0)))
  unfold roundedBase at c
  rw [z.fix] at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow26 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 26 := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_wide (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-8800000719)) (l:=(-1768259546)) (z.bd 10) (z.bd 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-15682526) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-1768259546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-8800000719:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-17652049224:ℤ):ℝ)*(ds 10).dx*(ds 10).s + (((9402401724:ℤ):ℝ)*(ds 10).dy*(ds 10).s + (((17652049224:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((-9402401724:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((-4840000000:ℤ):ℝ)*(ds 10).s*(ds 10).s + (((-4840000000:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow27 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 27 := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_wide (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-1768260719)) (l:=(-8799999546)) (z.bd 10) (z.bd 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-12166656) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-8799999546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-1768260719:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-17652049224:ℤ):ℝ)*(ds 10).dx*(ds 10).s + (((9402401724:ℤ):ℝ)*(ds 10).dy*(ds 10).s + (((17652049224:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((-9402401724:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((-4840000000:ℤ):ℝ)*(ds 10).s*(ds 10).s + (((-4840000000:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow28 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 28 := by
  have eq : (board t h 4).normalX false true*((board t h 2).cx false true-2*(board t h 4).x)+(board t h 4).normalY false true*((board t h 2).cy false true-2*(board t h 4).y) = 1 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).normalX false true*((⟨t 4,t 5,1,0⟩:Tile).cx false true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).x)+(⟨t 8,t 9,t 23,t 24⟩:Tile).normalY false true*((⟨t 4,t 5,1,0⟩:Tile).cy false true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted1]
  have c := tilted_wide (c:=(6736411344)) (h:=(-13132822689)) (i:=(18379628214)) (j:=(-7886017163)) (g:=(-7032871593)) (l:=(-5246805526)) (z.bd 4) (z.bd 2)
    (z.unit 4) (z.unit 2) (z.good 4) (z.good 2)
    (z.pack.2.2.2 4 2 (by decide)) false true false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((18379628214:ℤ):ℝ)*(ds 2).dx + (((-7886017163:ℤ):ℝ)*(ds 2).dy + (((-5246805526:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-18379628214:ℤ):ℝ)*(ds 4).dx + (((7886017163:ℤ):ℝ)*(ds 4).dy + (((-7032871593:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-7886017163:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((-18379628214:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((7886017163:ℤ):ℝ)*(ds 2).dx*(ds 4).s + (((18379628214:ℤ):ℝ)*(ds 2).dy*(ds 4).s + (((-3900000000:ℤ):ℝ)*(ds 4).s*(ds 4).s + (((6736411344:ℤ):ℝ)*(ds 2).s*(ds 2).s + (((-13132822689:ℤ):ℝ)*(ds 4).s*(ds 2).s + 0)))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow29 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 29 := by
  have eq : (board t h 1).normalX true true*((board t h 7).cx true false-2*(board t h 1).x)+(board t h 1).normalY true true*((board t h 7).cy true false-2*(board t h 1).y) = 1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX true true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cx true false-2*(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY true true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cy true false-2*(⟨t 2,t 3,1,0⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted2]
  have c := tilted_wide (c:=(6736411344)) (h:=(-13132822689)) (i:=(0)) (j:=(20000000000)) (g:=(-295024434)) (l:=(5246805526)) (z.bd 1) (z.bd 7)
    (z.unit 1) (z.unit 7) (z.good 1) (z.good 7)
    (z.pack.2.2.2 1 7 (by decide)) true true true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((-20000000000:ℤ):ℝ)*(ds 1).dy + (((-295024434:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((20000000000:ℤ):ℝ)*(ds 7).dy + (((5246805526:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((20000000000:ℤ):ℝ)*(ds 1).dx*(ds 1).s + (((0:ℤ):ℝ)*(ds 1).dy*(ds 1).s + (((-20000000000:ℤ):ℝ)*(ds 7).dx*(ds 1).s + (((0:ℤ):ℝ)*(ds 7).dy*(ds 1).s + (((-3900000000:ℤ):ℝ)*(ds 1).s*(ds 1).s + (((6736411344:ℤ):ℝ)*(ds 7).s*(ds 7).s + (((-13132822689:ℤ):ℝ)*(ds 1).s*(ds 7).s + 0)))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow30 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 30 := by
  have eq : (board t h 9).normalX true true*((board t h 3).cx true false-2*(board t h 9).x)+(board t h 9).normalY true true*((board t h 3).cy true false-2*(board t h 9).y) = 1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true true*((⟨t 6,t 7,t 21,t 22⟩:Tile).cx true false-2*(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true true*((⟨t 6,t 7,t 21,t 22⟩:Tile).cy true false-2*(⟨t 17,t 18,1,0⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted3]
  have c := tilted_wide (c:=(6933612737)) (h:=(-13527225474)) (i:=(0)) (j:=(20000000000)) (g:=(-5356692197)) (l:=(4124823750)) (z.bd 9) (z.bd 3)
    (z.unit 9) (z.unit 3) (z.good 9) (z.good 3)
    (z.pack.2.2.2 9 3 (by decide)) true true true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((20000000000:ℤ):ℝ)*(ds 3).dy + (((4124823750:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((-20000000000:ℤ):ℝ)*(ds 9).dy + (((-5356692197:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((20000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((0:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((-20000000000:ℤ):ℝ)*(ds 3).dx*(ds 9).s + (((0:ℤ):ℝ)*(ds 3).dy*(ds 9).s + (((-3900000000:ℤ):ℝ)*(ds 9).s*(ds 9).s + (((6933612737:ℤ):ℝ)*(ds 3).s*(ds 3).s + (((-13527225474:ℤ):ℝ)*(ds 9).s*(ds 3).s + 0)))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow31 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 31 := by
  have eq : (board t h 4).normalX false false*((board t h 10).cx true true-2*(board t h 4).x)+(board t h 4).normalY false false*((board t h 10).cy true true-2*(board t h 4).y) = 1 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).normalX false false*((⟨t 19,t 20,t 21,t 22⟩:Tile).cx true true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).x)+(⟨t 8,t 9,t 23,t 24⟩:Tile).normalY false false*((⟨t 19,t 20,t 21,t 22⟩:Tile).cy true true-2*(⟨t 8,t 9,t 23,t 24⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted4]
  have c := tilted_wide (c:=(5572423603)) (h:=(-10804847205)) (i:=(-18379628214)) (j:=(7886017163)) (g:=(2183666739)) (l:=(9124432962)) (z.bd 4) (z.bd 10)
    (z.unit 4) (z.unit 10) (z.good 4) (z.good 10)
    (z.pack.2.2.2 4 10 (by decide)) false false true true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((18379628214:ℤ):ℝ)*(ds 4).dx + (((-7886017163:ℤ):ℝ)*(ds 4).dy + (((2183666739:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((-18379628214:ℤ):ℝ)*(ds 10).dx + (((7886017163:ℤ):ℝ)*(ds 10).dy + (((9124432962:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((7886017163:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((18379628214:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((-7886017163:ℤ):ℝ)*(ds 10).dx*(ds 4).s + (((-18379628214:ℤ):ℝ)*(ds 10).dy*(ds 4).s + (((-3900000000:ℤ):ℝ)*(ds 4).s*(ds 4).s + (((5572423603:ℤ):ℝ)*(ds 10).s*(ds 10).s + (((-10804847205:ℤ):ℝ)*(ds 4).s*(ds 10).s + 0)))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wideRow32 (z : Stage t h ds r) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 32 := by
  have eq : (board t h 10).normalX false true*((board t h 7).cx false true-2*(board t h 10).x)+(board t h 10).normalY false true*((board t h 7).cy false true-2*(board t h 10).y) = 1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX false true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cx false true-2*(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY false true*((⟨t 13,t 14,t 23,t 24⟩:Tile).cy false true-2*(⟨t 19,t 20,t 21,t 22⟩:Tile).y) = 1
    norm_num [Tile.cx,Tile.cy,Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.tilted5]
  have c := tilted_wide (c:=(5572423603)) (h:=(-10804847205)) (i:=(17652049224)) (j:=(-9402401724)) (g:=(2155930174)) (l:=(-9124432962)) (z.bd 10) (z.bd 7)
    (z.unit 10) (z.unit 7) (z.good 10) (z.good 7)
    (z.pack.2.2.2 10 7 (by decide)) false true false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((17652049224:ℤ):ℝ)*(ds 7).dx + (((-9402401724:ℤ):ℝ)*(ds 7).dy + (((-9124432962:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((-17652049224:ℤ):ℝ)*(ds 10).dx + (((9402401724:ℤ):ℝ)*(ds 10).dy + (((2155930174:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-9402401724:ℤ):ℝ)*(ds 10).dx*(ds 10).s + (((-17652049224:ℤ):ℝ)*(ds 10).dy*(ds 10).s + (((9402401724:ℤ):ℝ)*(ds 7).dx*(ds 10).s + (((17652049224:ℤ):ℝ)*(ds 7).dy*(ds 10).s + (((-3900000000:ℤ):ℝ)*(ds 10).s*(ds 10).s + (((5572423603:ℤ):ℝ)*(ds 7).s*(ds 7).s + (((-10804847205:ℤ):ℝ)*(ds 10).s*(ds 7).s + 0)))))))
  unfold roundedBase at c
  push_cast at c ⊢
  linarith only [c]

theorem wide (z : Stage t h ds r) :
    ∀ i : Fin 33, -(wideFee:ℝ)*size ds -
      (if i.val < 10 then 20000000000*(r^2-(t 25)^2) else 0) ≤ W.gap (vecMove ds) i := by
  intro i
  fin_cases i
  · exact wideRow0 z
  · exact wideRow1 z
  · exact wideRow2 z
  · exact wideRow3 z
  · exact wideRow4 z
  · exact wideRow5 z
  · exact wideRow6 z
  · exact wideRow7 z
  · exact wideRow8 z
  · exact wideRow9 z
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow10 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow11 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow12 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow13 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow14 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow15 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow16 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow17 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow18 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow19 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow20 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow21 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow22 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow23 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow24 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow25 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow26 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow27 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow28 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow29 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow30 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow31 z)
  · exact le_trans (le_of_eq (sub_zero _)) (wideRow32 z)

end Deviation
end
end LocalEleven
