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

theorem wideRow28 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 28 := by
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

theorem wideRow29 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 29 := by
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

theorem wideRow30 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 30 := by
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

theorem wideRow31 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 31 := by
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

theorem wideRow32 (z : Attempt t h ds) : -(wideFee:ℝ)*size ds ≤ W.gap (vecMove ds) 32 := by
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

end
end LocalEleven
