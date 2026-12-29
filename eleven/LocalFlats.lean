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

theorem row10 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 10) (vecMove ds) := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(-8753506116)) (l:=(9600000547)) (z.small 1) (z.small 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-9778595) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((9600000547:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-8753506116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row11 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 11) (vecMove ds) := by
  have eq : (board t h 1).normalX false true*((board t h 0).x-(board t h 1).x)+(board t h 1).normalY false true*((board t h 0).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false true*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false true*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel1]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(9599999884)) (l:=(-8753505453)) (z.small 1) (z.small 0)
    (z.unit 1) (z.unit 0) (z.good 1) (z.good 0)
    (z.pack.2.2.2 1 0 (by decide)) false true (-601842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((20000000000:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((-8753505453:ℤ):ℝ)*(ds 0).s + (((-20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((9599999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row12 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 12) (vecMove ds) := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(-9556649980)) (l:=(9599999234)) (z.small 2) (z.small 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (9962295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((9599999234:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((-9556649980:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row13 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 13) (vecMove ds) := by
  have eq : (board t h 2).normalX true false*((board t h 0).x-(board t h 2).x)+(board t h 2).normalY true false*((board t h 0).y-(board t h 2).y)=1 := by
    change (⟨t 4,t 5,1,0⟩:Tile).normalX true false*((⟨t 0,t 1,1,0⟩:Tile).x-(⟨t 4,t 5,1,0⟩:Tile).x)+(⟨t 4,t 5,1,0⟩:Tile).normalY true false*((⟨t 0,t 1,1,0⟩:Tile).y-(⟨t 4,t 5,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel2]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(9600000020)) (l:=(-9556650766)) (z.small 2) (z.small 0)
    (z.unit 2) (z.unit 0) (z.good 2) (z.good 0)
    (z.pack.2.2.2 2 0 (by decide)) true false (19540620) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((-20000000000:ℤ):ℝ)*(ds 0).dy + (((-9556650766:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((20000000000:ℤ):ℝ)*(ds 2).dy + (((9600000020:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row14 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 14) (vecMove ds) := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(-9599999884)) (l:=(0)) (z.small 1) (z.small 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (601842) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((-9599999884:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row15 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 15) (vecMove ds) := by
  have eq : (board t h 1).normalX false false*((board t h 6).x-(board t h 1).x)+(board t h 1).normalY false false*((board t h 6).y-(board t h 1).y)=1 := by
    change (⟨t 2,t 3,1,0⟩:Tile).normalX false false*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 2,t 3,1,0⟩:Tile).x)+(⟨t 2,t 3,1,0⟩:Tile).normalY false false*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 2,t 3,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel3]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(3796316116)) (l:=(0)) (z.small 1) (z.small 6)
    (z.unit 1) (z.unit 6) (z.good 1) (z.good 6)
    (z.pack.2.2.2 1 6 (by decide)) false false (7300000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((20000000000:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((3796316116:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((-20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row16 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 16) (vecMove ds) := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_row (i:=(7886017163)) (j:=(18379628214)) (g:=(-9600000333)) (l:=(8940936000)) (z.small 7) (z.small 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (-4470468) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((8940936000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((-9600000333:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row17 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 17) (vecMove ds) := by
  have eq : (board t h 7).normalX true true*((board t h 4).x-(board t h 7).x)+(board t h 7).normalY true true*((board t h 4).y-(board t h 7).y)=1 := by
    change (⟨t 13,t 14,t 23,t 24⟩:Tile).normalX true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).x-(⟨t 13,t 14,t 23,t 24⟩:Tile).x)+(⟨t 13,t 14,t 23,t 24⟩:Tile).normalY true true*((⟨t 8,t 9,t 23,t 24⟩:Tile).y-(⟨t 13,t 14,t 23,t 24⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel4]
  have c := parallel_row (i:=(7886017163)) (j:=(18379628214)) (g:=(8940935667)) (l:=(-9600000000)) (z.small 7) (z.small 4)
    (z.unit 7) (z.unit 4) (z.good 7) (z.good 4)
    (z.pack.2.2.2 7 4 (by decide)) true true (4800000) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((7886017163:ℤ):ℝ)*(ds 4).dx + (((18379628214:ℤ):ℝ)*(ds 4).dy + (((-9600000000:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((-7886017163:ℤ):ℝ)*(ds 7).dx + (((-18379628214:ℤ):ℝ)*(ds 7).dy + (((8940935667:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row18 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 18) (vecMove ds) := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_row (i:=(0)) (j:=(20000000000)) (g:=(-9600000531)) (l:=(7266744766)) (z.small 8) (z.small 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (-8395667) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((7266744766:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((-9600000531:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row19 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 19) (vecMove ds) := by
  have eq : (board t h 8).normalX true true*((board t h 1).x-(board t h 8).x)+(board t h 8).normalY true true*((board t h 1).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX true true*((⟨t 2,t 3,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY true true*((⟨t 2,t 3,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel5]
  have c := parallel_row (i:=(0)) (j:=(20000000000)) (g:=(7266743469)) (l:=(-9599999234)) (z.small 8) (z.small 1)
    (z.unit 8) (z.unit 1) (z.good 8) (z.good 1)
    (z.pack.2.2.2 8 1 (by decide)) true true (37705) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((20000000000:ℤ):ℝ)*(ds 1).dy + (((-9599999234:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((-20000000000:ℤ):ℝ)*(ds 8).dy + (((7266743469:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row20 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 20) (vecMove ds) := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(-9599999884)) (l:=(6746906193)) (z.small 8) (z.small 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (10601842) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((6746906193:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((-9599999884:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row21 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 21) (vecMove ds) := by
  have eq : (board t h 8).normalX false false*((board t h 5).x-(board t h 8).x)+(board t h 8).normalY false false*((board t h 5).y-(board t h 8).y)=1 := by
    change (⟨t 15,t 16,1,0⟩:Tile).normalX false false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 15,t 16,1,0⟩:Tile).x)+(⟨t 15,t 16,1,0⟩:Tile).normalY false false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 15,t 16,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel6]
  have c := parallel_row (i:=(-20000000000)) (j:=(0)) (g:=(6746906116)) (l:=(-9599999807)) (z.small 8) (z.small 5)
    (z.unit 8) (z.unit 5) (z.good 8) (z.good 5)
    (z.pack.2.2.2 8 5 (by decide)) false false (18775295) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((-20000000000:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((-9599999807:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((20000000000:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((6746906116:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row22 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 22) (vecMove ds) := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(8066744766)) (l:=(9599999469)) (z.small 9) (z.small 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-11204333) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((9599999469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((8066744766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row23 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 23) (vecMove ds) := by
  have eq : (board t h 9).normalX true false*((board t h 5).x-(board t h 9).x)+(board t h 9).normalY true false*((board t h 5).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX true false*((⟨t 10,t 11,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY true false*((⟨t 10,t 11,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel7]
  have c := parallel_row (i:=(0)) (j:=(-20000000000)) (g:=(9600000766)) (l:=(8066743469)) (z.small 9) (z.small 5)
    (z.unit 9) (z.unit 5) (z.good 9) (z.good 5)
    (z.pack.2.2.2 9 5 (by decide)) true false (-10437705) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((-20000000000:ℤ):ℝ)*(ds 5).dy + (((8066743469:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((20000000000:ℤ):ℝ)*(ds 9).dy + (((9600000766:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row24 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 24) (vecMove ds) := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(-6649409807)) (l:=(0)) (z.small 9) (z.small 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-7300000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((-6649409807:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row25 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 25) (vecMove ds) := by
  have eq : (board t h 9).normalX false true*((board t h 6).x-(board t h 9).x)+(board t h 9).normalY false true*((board t h 6).y-(board t h 9).y)=1 := by
    change (⟨t 17,t 18,1,0⟩:Tile).normalX false true*((⟨t 12,h,1,0⟩:Tile).x-(⟨t 17,t 18,1,0⟩:Tile).x)+(⟨t 17,t 18,1,0⟩:Tile).normalY false true*((⟨t 12,h,1,0⟩:Tile).y-(⟨t 17,t 18,1,0⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel8]
  have c := parallel_row (i:=(20000000000)) (j:=(0)) (g:=(7550590193)) (l:=(0)) (z.small 9) (z.small 6)
    (z.unit 9) (z.unit 6) (z.good 9) (z.good 6)
    (z.pack.2.2.2 9 6 (by decide)) false true (-200000) rfl rfl eq
    (by decide +kernel) (Or.inr z.fix)
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((0:ℤ):ℝ)*(ds 3).dx + (((0:ℤ):ℝ)*(ds 3).dy + (((0:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((20000000000:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((-20000000000:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((7550590193:ℤ):ℝ)*(ds 9).s + (((0:ℤ):ℝ)*(ds 10).dx + (((0:ℤ):ℝ)*(ds 10).dy + (((0:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row26 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 26) (vecMove ds) := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_row (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-9600000719)) (l:=(-968259546)) (z.small 10) (z.small 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-16082526) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-968259546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-9600000719:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

theorem row27 (z : Trial t h ds) : -(E:ℝ)*size ds ≤ Cone.dot (A 27) (vecMove ds) := by
  have eq : (board t h 10).normalX true false*((board t h 3).x-(board t h 10).x)+(board t h 10).normalY true false*((board t h 3).y-(board t h 10).y)=1 := by
    change (⟨t 19,t 20,t 21,t 22⟩:Tile).normalX true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).x-(⟨t 19,t 20,t 21,t 22⟩:Tile).x)+(⟨t 19,t 20,t 21,t 22⟩:Tile).normalY true false*((⟨t 6,t 7,t 21,t 22⟩:Tile).y-(⟨t 19,t 20,t 21,t 22⟩:Tile).y)=1
    norm_num [Tile.normalX,Tile.normalY,sn]
    linarith only [z.ct.parallel9]
  have c := parallel_row (i:=(-9402401724)) (j:=(-17652049224)) (g:=(-968260719)) (l:=(-9599999546)) (z.small 10) (z.small 3)
    (z.unit 10) (z.unit 3) (z.good 10) (z.good 3)
    (z.pack.2.2.2 10 3 (by decide)) true false (-11766656) rfl rfl eq
    (by decide +kernel) (Or.inl (by decide +kernel))
  rw [Cone.dot,sum31]
  change -(E:ℝ)*size ds ≤ (((0:ℤ):ℝ)*(ds 0).dx + (((0:ℤ):ℝ)*(ds 0).dy + (((0:ℤ):ℝ)*(ds 0).s + (((0:ℤ):ℝ)*(ds 1).dx + (((0:ℤ):ℝ)*(ds 1).dy + (((0:ℤ):ℝ)*(ds 1).s + (((0:ℤ):ℝ)*(ds 2).dx + (((0:ℤ):ℝ)*(ds 2).dy + (((0:ℤ):ℝ)*(ds 2).s + (((-9402401724:ℤ):ℝ)*(ds 3).dx + (((-17652049224:ℤ):ℝ)*(ds 3).dy + (((-9599999546:ℤ):ℝ)*(ds 3).s + (((0:ℤ):ℝ)*(ds 4).dx + (((0:ℤ):ℝ)*(ds 4).dy + (((0:ℤ):ℝ)*(ds 4).s + (((0:ℤ):ℝ)*(ds 5).dx + (((0:ℤ):ℝ)*(ds 5).dy + (((0:ℤ):ℝ)*(ds 5).s + (((0:ℤ):ℝ)*(ds 6).dx + (((0:ℤ):ℝ)*(ds 7).dx + (((0:ℤ):ℝ)*(ds 7).dy + (((0:ℤ):ℝ)*(ds 7).s + (((0:ℤ):ℝ)*(ds 8).dx + (((0:ℤ):ℝ)*(ds 8).dy + (((0:ℤ):ℝ)*(ds 8).s + (((0:ℤ):ℝ)*(ds 9).dx + (((0:ℤ):ℝ)*(ds 9).dy + (((0:ℤ):ℝ)*(ds 9).s + (((9402401724:ℤ):ℝ)*(ds 10).dx + (((17652049224:ℤ):ℝ)*(ds 10).dy + (((-968260719:ℤ):ℝ)*(ds 10).s + 0)))))))))))))))))))))))))))))))
  push_cast at c ⊢
  linarith only [c,z.fix]

end
end LocalEleven
