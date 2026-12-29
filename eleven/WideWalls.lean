module
public import WideSetup
@[expose] public section
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open SquareGrid
noncomputable section
variable {t : Vec 26} {h : ℝ} {ds : Moves}

theorem wideRow0 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 0 := by
  have eq : (board t h 0).cx true false ^ 2 + (board t h 0).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 0,t 1,1,0⟩:Tile).cx true false ^ 2 + (⟨t 0,t 1,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall1]
  have c := wall_wide (c:=(-19000000000)) (h:=(-19000000000)) (z:=(20320889343)) (i:=(-79049178468)) (j:=(39914378905)) (g:=(-19567399781)) (z.bd 0) (z.unit 0) (z.good 0)
    z.upper z.pack.1 (z.pack.2.2.1 0) true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((-79049178468:ℤ):ℝ)*(ds 0).dx + (((39914378905:ℤ):ℝ)*(ds 0).dy + (((-19567399781:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).dx + (((-19000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).dy + (((-19000000000:ℤ):ℝ)*(ds 0).dx*(ds 0).s + (((-19000000000:ℤ):ℝ)*(ds 0).dy*(ds 0).s + (((20320889343:ℤ):ℝ)*(ds 0).s*(ds 0).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow1 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 1 := by
  have eq : (board t h 2).cx true true ^ 2 + (board t h 2).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 4,t 5,1,0⟩:Tile).cx true true ^ 2 + (⟨t 4,t 5,1,0⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall2]
  have c := wall_wide (c:=(19000000000)) (h:=(-19000000000)) (z:=(20342025263)) (i:=(-78962479959)) (j:=(-40085621095)) (g:=(19438429432)) (z.bd 2) (z.unit 2) (z.good 2)
    z.upper z.pack.1 (z.pack.2.2.1 2) true true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((-78962479959:ℤ):ℝ)*(ds 2).dx + (((-40085621095:ℤ):ℝ)*(ds 2).dy + (((19438429432:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).dx + (((-19000000000:ℤ):ℝ)*(ds 2).dy*(ds 2).dy + (((19000000000:ℤ):ℝ)*(ds 2).dx*(ds 2).s + (((-19000000000:ℤ):ℝ)*(ds 2).dy*(ds 2).s + (((20342025263:ℤ):ℝ)*(ds 2).s*(ds 2).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow2 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 2 := by
  have eq : (board t h 3).cx false false ^ 2 + (board t h 3).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false false ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall3]
  have c := wall_wide (c:=(-7837165125)) (h:=(25701728401)) (z:=(17146655773)) (i:=(85541535586)) (j:=(-22903623062)) (g:=(33133311546)) (z.bd 3) (z.unit 3) (z.good 3)
    z.upper z.pack.1 (z.pack.2.2.1 3) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((85541535586:ℤ):ℝ)*(ds 3).dx + (((-22903623062:ℤ):ℝ)*(ds 3).dy + (((33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 3).dx*(ds 3).dx + (((-19000000000:ℤ):ℝ)*(ds 3).dy*(ds 3).dy + (((-7837165125:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((25701728401:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((17146655773:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow3 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 3 := by
  have eq : (board t h 3).cx false true ^ 2 + (board t h 3).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall4]
  have c := wall_wide (c:=(25701728401)) (h:=(7837165125)) (z:=(17146655773)) (i:=(66736732138)) (j:=(-58207721511)) (g:=(-33133311546)) (z.bd 3) (z.unit 3) (z.good 3)
    z.upper z.pack.1 (z.pack.2.2.1 3) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((66736732138:ℤ):ℝ)*(ds 3).dx + (((-58207721511:ℤ):ℝ)*(ds 3).dy + (((-33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 3).dx*(ds 3).dx + (((-19000000000:ℤ):ℝ)*(ds 3).dy*(ds 3).dy + (((25701728401:ℤ):ℝ)*(ds 3).dx*(ds 3).s + (((7837165125:ℤ):ℝ)*(ds 3).dy*(ds 3).s + (((17146655773:ℤ):ℝ)*(ds 3).s*(ds 3).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow4 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 4 := by
  have eq : (board t h 4).cx false true ^ 2 + (board t h 4).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx false true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall5]
  have c := wall_wide (c:=(24952363109)) (h:=(9968930498)) (z:=(17146655773)) (i:=(-15635375302)) (j:=(-87163440151)) (g:=(33133311546)) (z.bd 4) (z.unit 4) (z.good 4)
    z.upper z.pack.1 (z.pack.2.2.1 4) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-15635375302:ℤ):ℝ)*(ds 4).dx + (((-87163440151:ℤ):ℝ)*(ds 4).dy + (((33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 4).dx*(ds 4).dx + (((-19000000000:ℤ):ℝ)*(ds 4).dy*(ds 4).dy + (((24952363109:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((9968930498:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((17146655773:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow5 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 5 := by
  have eq : (board t h 4).cx true true ^ 2 + (board t h 4).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx true true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall6]
  have c := wall_wide (c:=(9968930498)) (h:=(-24952363109)) (z:=(17146655773)) (i:=(-52394631731)) (j:=(-71391405825)) (g:=(-33133311546)) (z.bd 4) (z.unit 4) (z.good 4)
    z.upper z.pack.1 (z.pack.2.2.1 4) true true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-52394631731:ℤ):ℝ)*(ds 4).dx + (((-71391405825:ℤ):ℝ)*(ds 4).dy + (((-33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 4).dx*(ds 4).dx + (((-19000000000:ℤ):ℝ)*(ds 4).dy*(ds 4).dy + (((9968930498:ℤ):ℝ)*(ds 4).dx*(ds 4).s + (((-24952363109:ℤ):ℝ)*(ds 4).dy*(ds 4).s + (((17146655773:ℤ):ℝ)*(ds 4).s*(ds 4).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow6 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 6 := by
  have eq : (board t h 5).cx false false ^ 2 + (board t h 5).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 10,t 11,1,0⟩:Tile).cx false false ^ 2 + (⟨t 10,t 11,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall7]
  have c := wall_wide (c:=(-19000000000)) (h:=(19000000000)) (z:=(20959628362)) (i:=(45617333063)) (j:=(75901180387)) (g:=(-15141923662)) (z.bd 5) (z.unit 5) (z.good 5)
    z.upper z.pack.1 (z.pack.2.2.1 5) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((45617333063:ℤ):ℝ)*(ds 5).dx + (((75901180387:ℤ):ℝ)*(ds 5).dy + (((-15141923662:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).dx + (((-19000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).dy + (((-19000000000:ℤ):ℝ)*(ds 5).dx*(ds 5).s + (((19000000000:ℤ):ℝ)*(ds 5).dy*(ds 5).s + (((20959628362:ℤ):ℝ)*(ds 5).s*(ds 5).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow7 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 7 := by
  have eq : (board t h 8).cx true false ^ 2 + (board t h 8).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 15,t 16,1,0⟩:Tile).cx true false ^ 2 + (⟨t 15,t 16,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall8]
  have c := wall_wide (c:=(-19000000000)) (h:=(-19000000000)) (z:=(19577508676)) (i:=(-34382666937)) (j:=(81607367769)) (g:=(23612350416)) (z.bd 8) (z.unit 8) (z.good 8)
    z.upper z.pack.1 (z.pack.2.2.1 8) true false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((-34382666937:ℤ):ℝ)*(ds 8).dx + (((81607367769:ℤ):ℝ)*(ds 8).dy + (((23612350416:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).dx + (((-19000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).dy + (((-19000000000:ℤ):ℝ)*(ds 8).dx*(ds 8).s + (((-19000000000:ℤ):ℝ)*(ds 8).dy*(ds 8).s + (((19577508676:ℤ):ℝ)*(ds 8).s*(ds 8).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow8 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 8 := by
  have eq : (board t h 9).cx false false ^ 2 + (board t h 9).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 17,t 18,1,0⟩:Tile).cx false false ^ 2 + (⟨t 17,t 18,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall9]
  have c := wall_wide (c:=(-19000000000)) (h:=(19000000000)) (z:=(19793000480)) (i:=(80950821532)) (j:=(35901180387)) (g:=(22524820573)) (z.bd 9) (z.unit 9) (z.good 9)
    z.upper z.pack.1 (z.pack.2.2.1 9) false false eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((80950821532:ℤ):ℝ)*(ds 9).dx + (((35901180387:ℤ):ℝ)*(ds 9).dy + (((22524820573:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).dx + (((-19000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).dy + (((-19000000000:ℤ):ℝ)*(ds 9).dx*(ds 9).s + (((19000000000:ℤ):ℝ)*(ds 9).dy*(ds 9).s + (((19793000480:ℤ):ℝ)*(ds 9).s*(ds 9).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

theorem wideRow9 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 9 := by
  have eq : (board t h 10).cx false true ^ 2 + (board t h 10).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 19,t 20,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall10]
  have c := wall_wide (c:=(25701728401)) (h:=(7837165125)) (z:=(21862525641)) (i:=(29276783648)) (j:=(-83575117105)) (g:=(-2565051281)) (z.bd 10) (z.unit 10) (z.good 10)
    z.upper z.pack.1 (z.pack.2.2.1 10) false true eq (by decide +kernel)
  rw [Multiplier.Table.gap,Cone.dot,sum31]
  change -(wideFee:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((29276783648:ℤ):ℝ)*(ds 10).dx + (((-83575117105:ℤ):ℝ)*(ds 10).dy + (((-2565051281:ℤ):ℝ)*(ds 10).s + 0))))))))))))))))))))))))))))))) + (((-19000000000:ℤ):ℝ)*(ds 10).dx*(ds 10).dx + (((-19000000000:ℤ):ℝ)*(ds 10).dy*(ds 10).dy + (((25701728401:ℤ):ℝ)*(ds 10).dx*(ds 10).s + (((7837165125:ℤ):ℝ)*(ds 10).dy*(ds 10).s + (((21862525641:ℤ):ℝ)*(ds 10).s*(ds 10).s + 0)))))
  push_cast at c ⊢
  linarith only [c]

end
end LocalEleven
