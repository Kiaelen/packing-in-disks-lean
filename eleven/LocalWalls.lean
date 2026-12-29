module
public import LocalSetup
@[expose] public section
namespace LocalEleven
open Quadratic ElevenRoot
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open SquareGrid
noncomputable section
variable {t : Vec 26} {h : ℝ} {ds : Moves}

theorem row0 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 0) (vecMove ds) := by
  have eq : (board t h 0).cx true false ^ 2 + (board t h 0).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 0,t 1,1,0⟩:Tile).cx true false ^ 2 + (⟨t 0,t 1,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall1]
  have c := wall_row (i:=(-79049178468)) (j:=(39914378905)) (g:=(-19567399781)) (z.small 0) (z.unit 0) (z.good 0)
    z.upper z.pack.1 (z.pack.2.2.1 0) true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((-79049178468:ℤ):ℝ)*(ds 0).dx + (((39914378905:ℤ):ℝ)*(ds 0).dy + (((-19567399781:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row1 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 1) (vecMove ds) := by
  have eq : (board t h 2).cx true true ^ 2 + (board t h 2).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 4,t 5,1,0⟩:Tile).cx true true ^ 2 + (⟨t 4,t 5,1,0⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall2]
  have c := wall_row (i:=(-78962479959)) (j:=(-40085621095)) (g:=(19438429432)) (z.small 2) (z.unit 2) (z.good 2)
    z.upper z.pack.1 (z.pack.2.2.1 2) true true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((-78962479959:ℤ):ℝ)*(ds 2).dx + (((-40085621095:ℤ):ℝ)*(ds 2).dy + (((19438429432:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row2 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 2) (vecMove ds) := by
  have eq : (board t h 3).cx false false ^ 2 + (board t h 3).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false false ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall3]
  have c := wall_row (i:=(85541535586)) (j:=(-22903623062)) (g:=(33133311546)) (z.small 3) (z.unit 3) (z.good 3)
    z.upper z.pack.1 (z.pack.2.2.1 3) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((85541535586:ℤ):ℝ)*(ds 3).dx + (((-22903623062:ℤ):ℝ)*(ds 3).dy + (((33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row3 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 3) (vecMove ds) := by
  have eq : (board t h 3).cx false true ^ 2 + (board t h 3).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 6,t 7,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 6,t 7,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall4]
  have c := wall_row (i:=(66736732138)) (j:=(-58207721511)) (g:=(-33133311546)) (z.small 3) (z.unit 3) (z.good 3)
    z.upper z.pack.1 (z.pack.2.2.1 3) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((66736732138:ℤ):ℝ)*(ds 3).dx + (((-58207721511:ℤ):ℝ)*(ds 3).dy + (((-33133311546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row4 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 4) (vecMove ds) := by
  have eq : (board t h 4).cx false true ^ 2 + (board t h 4).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx false true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall5]
  have c := wall_row (i:=(-15635375302)) (j:=(-87163440151)) (g:=(33133311546)) (z.small 4) (z.unit 4) (z.good 4)
    z.upper z.pack.1 (z.pack.2.2.1 4) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-15635375302:ℤ):ℝ)*(ds 4).dx + (((-87163440151:ℤ):ℝ)*(ds 4).dy + (((33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row5 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 5) (vecMove ds) := by
  have eq : (board t h 4).cx true true ^ 2 + (board t h 4).cy true true ^ 2 = (2*t 25)^2 := by
    change (⟨t 8,t 9,t 23,t 24⟩:Tile).cx true true ^ 2 + (⟨t 8,t 9,t 23,t 24⟩:Tile).cy true true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall6]
  have c := wall_row (i:=(-52394631731)) (j:=(-71391405825)) (g:=(-33133311546)) (z.small 4) (z.unit 4) (z.good 4)
    z.upper z.pack.1 (z.pack.2.2.1 4) true true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((-52394631731:ℤ):ℝ)*(ds 4).dx + (((-71391405825:ℤ):ℝ)*(ds 4).dy + (((-33133311546:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row6 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 6) (vecMove ds) := by
  have eq : (board t h 5).cx false false ^ 2 + (board t h 5).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 10,t 11,1,0⟩:Tile).cx false false ^ 2 + (⟨t 10,t 11,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall7]
  have c := wall_row (i:=(45617333063)) (j:=(75901180387)) (g:=(-15141923662)) (z.small 5) (z.unit 5) (z.good 5)
    z.upper z.pack.1 (z.pack.2.2.1 5) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((45617333063:ℤ):ℝ)*(ds 5).dx + (((75901180387:ℤ):ℝ)*(ds 5).dy + (((-15141923662:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row7 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 7) (vecMove ds) := by
  have eq : (board t h 8).cx true false ^ 2 + (board t h 8).cy true false ^ 2 = (2*t 25)^2 := by
    change (⟨t 15,t 16,1,0⟩:Tile).cx true false ^ 2 + (⟨t 15,t 16,1,0⟩:Tile).cy true false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall8]
  have c := wall_row (i:=(-34382666937)) (j:=(81607367769)) (g:=(23612350416)) (z.small 8) (z.unit 8) (z.good 8)
    z.upper z.pack.1 (z.pack.2.2.1 8) true false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((-34382666937:ℤ):ℝ)*(ds 8).dx + (((81607367769:ℤ):ℝ)*(ds 8).dy + (((23612350416:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row8 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 8) (vecMove ds) := by
  have eq : (board t h 9).cx false false ^ 2 + (board t h 9).cy false false ^ 2 = (2*t 25)^2 := by
    change (⟨t 17,t 18,1,0⟩:Tile).cx false false ^ 2 + (⟨t 17,t 18,1,0⟩:Tile).cy false false ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall9]
  have c := wall_row (i:=(80950821532)) (j:=(35901180387)) (g:=(22524820573)) (z.small 9) (z.unit 9) (z.good 9)
    z.upper z.pack.1 (z.pack.2.2.1 9) false false eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((80950821532:ℤ):ℝ)*(ds 9).dx + (((35901180387:ℤ):ℝ)*(ds 9).dy + (((22524820573:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row9 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 9) (vecMove ds) := by
  have eq : (board t h 10).cx false true ^ 2 + (board t h 10).cy false true ^ 2 = (2*t 25)^2 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).cx false true ^ 2 + (⟨t 19,t 20,t 21,t 22⟩:Tile).cy false true ^ 2 = _
    norm_num [Tile.cx,Tile.cy,sn]
    linarith only [z.ct.wall10]
  have c := wall_row (i:=(29276783648)) (j:=(-83575117105)) (g:=(-2565051281)) (z.small 10) (z.unit 10) (z.good 10)
    z.upper z.pack.1 (z.pack.2.2.1 10) false true eq (by decide +kernel)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((29276783648:ℤ):ℝ)*(ds 10).dx + (((-83575117105:ℤ):ℝ)*(ds 10).dy + (((-2565051281:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

end
end LocalEleven
