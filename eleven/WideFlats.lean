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

theorem wideRow10 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 10 := by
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

theorem wideRow11 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 11 := by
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

theorem wideRow12 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 12 := by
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

theorem wideRow13 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 13 := by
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

theorem wideRow14 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 14 := by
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

theorem wideRow15 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 15 := by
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

theorem wideRow16 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 16 := by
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

theorem wideRow17 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 17 := by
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

theorem wideRow18 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 18 := by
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

theorem wideRow19 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 19 := by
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

theorem wideRow20 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 20 := by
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

theorem wideRow21 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 21 := by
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

theorem wideRow22 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 22 := by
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

theorem wideRow23 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 23 := by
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

theorem wideRow24 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 24 := by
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

theorem wideRow25 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 25 := by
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

theorem wideRow26 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 26 := by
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

theorem wideRow27 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 27 := by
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

end
end LocalEleven
