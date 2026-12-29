module
public import QBoard
@[expose] public section
namespace ElevenRoot
open Quadratic
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

open SquareGrid
variable {t : Vec 26} {h : ℝ}

private theorem four_faces {p q : Tile} {a b : TileBox} (ha : a.Good p)
    (hb : b.Good q) (k d : Bool)
    (hh : ∀ s v, TileBox.faceCheck a b k d s v = true) :
    ∀ s v, Face p q k d s v :=
  fun s v => TileBox.face_sound ha hb k d s v (hh s v)

/- At a contact, use the exact equation. For all remaining corners
use the certified interval test on the entire slider interval. -/
private theorem w1 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 0) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 0) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 0) (coord he 25) false true (by decide +kernel)
  · change Wall ⟨t 0,t 1,1,0⟩ (t 25) true false
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall1]
  · exact TileBox.wall_sound (good he hm 0) (coord he 25) true true (by decide +kernel)

private theorem w2 (he : Enclosed t) (_hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 1) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 1) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 1) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 1) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 1) (coord he 25) true true (by decide +kernel)

private theorem w3 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 2) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 2) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 2) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 2) (coord he 25) true false (by decide +kernel)
  · change Wall ⟨t 4,t 5,1,0⟩ (t 25) true true
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall2]

private theorem w4 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 3) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · change Wall ⟨t 6,t 7,t 21,t 22⟩ (t 25) false false
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall3]
  · change Wall ⟨t 6,t 7,t 21,t 22⟩ (t 25) false true
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall4]
  · exact TileBox.wall_sound (good he hm 3) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 3) (coord he 25) true true (by decide +kernel)

private theorem w5 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 4) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 4) (coord he 25) false false (by decide +kernel)
  · change Wall ⟨t 8,t 9,t 23,t 24⟩ (t 25) false true
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall5]
  · exact TileBox.wall_sound (good he hm 4) (coord he 25) true false (by decide +kernel)
  · change Wall ⟨t 8,t 9,t 23,t 24⟩ (t 25) true true
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall6]

private theorem w6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 5) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · change Wall ⟨t 10,t 11,1,0⟩ (t 25) false false
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall7]
  · exact TileBox.wall_sound (good he hm 5) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 5) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 5) (coord he 25) true true (by decide +kernel)

private theorem w7 (he : Enclosed t) (_hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 6) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 6) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 6) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 6) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 6) (coord he 25) true true (by decide +kernel)

private theorem w8 (he : Enclosed t) (_hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 7) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 7) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 7) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 7) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 7) (coord he 25) true true (by decide +kernel)

private theorem w9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 8) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 8) (coord he 25) false false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 8) (coord he 25) false true (by decide +kernel)
  · change Wall ⟨t 15,t 16,1,0⟩ (t 25) true false
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall8]
  · exact TileBox.wall_sound (good he hm 8) (coord he 25) true true (by decide +kernel)

private theorem w10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 9) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · change Wall ⟨t 17,t 18,1,0⟩ (t 25) false false
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall9]
  · exact TileBox.wall_sound (good he hm 9) (coord he 25) false true (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 9) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 9) (coord he 25) true true (by decide +kernel)

private theorem w11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    ∀ s v, Wall (board t h 10) (t 25) s v := by
  intro s v
  cases s <;> cases v
  · exact TileBox.wall_sound (good he hm 10) (coord he 25) false false (by decide +kernel)
  · change Wall ⟨t 19,t 20,t 21,t 22⟩ (t 25) false true
    norm_num [Wall,Tile.cx,Tile.cy,sn]
    linarith only [hc.wall10]
  · exact TileBox.wall_sound (good he hm 10) (coord he 25) true false (by decide +kernel)
  · exact TileBox.wall_sound (good he hm 10) (coord he 25) true true (by decide +kernel)

theorem all_walls (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) (i : Fin 11) :
    ∀ s v, Wall (board t h i) (t 25) s v := by
  fin_cases i
  · exact w1 he hc hm
  · exact w2 he hc hm
  · exact w3 he hc hm
  · exact w4 he hc hm
  · exact w5 he hc hm
  · exact w6 he hc hm
  · exact w7 he hc hm
  · exact w8 he hc hm
  · exact w9 he hc hm
  · exact w10 he hc hm
  · exact w11 he hc hm

private theorem a1_2 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 1).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 1)) (q:=(board t h 0)) (units hc h 0) false true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 2,t 3,1,0⟩ ⟨t 0,t 1,1,0⟩ false true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel1]
  · change Face ⟨t 2,t 3,1,0⟩ ⟨t 0,t 1,1,0⟩ false true false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel1]
  · exact TileBox.face_sound (good he hm 1) (good he hm 0) false true true false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 1) (good he hm 0) false true true true (by decide +kernel)

private theorem a1_3 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 2).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 2)) (q:=(board t h 0)) (units hc h 0) true false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 2) (good he hm 0) true false false false (by decide +kernel)
  · change Face ⟨t 4,t 5,1,0⟩ ⟨t 0,t 1,1,0⟩ true false false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel2]
  · exact TileBox.face_sound (good he hm 2) (good he hm 0) true false true false (by decide +kernel)
  · change Face ⟨t 4,t 5,1,0⟩ ⟨t 0,t 1,1,0⟩ true false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel2]

private theorem a1_4 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 3).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 3)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 3) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_5 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 4).pose 1 := by
  apply from_face (p:=(board t h 0)) (q:=(board t h 4)) (units hc h 4) true true
  exact four_faces (good he hm 0) (good he hm 4) _ _ (by decide +kernel)

private theorem a1_6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 5).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 5)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 5) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 6).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 6)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 6) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 7).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 7)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 7) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 8) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 9) (good he hm 0) _ _ (by decide +kernel)

private theorem a1_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 0).pose (board t h 10).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 10)) (q:=(board t h 0)) (units hc h 0) false true
  exact four_faces (good he hm 10) (good he hm 0) _ _ (by decide +kernel)

private theorem a2_3 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 2).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 2)) (q:=(board t h 1)) (units hc h 1) true false
  exact four_faces (good he hm 2) (good he hm 1) _ _ (by decide +kernel)

private theorem a2_4 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 3).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 3)) (q:=(board t h 1)) (units hc h 1) false true
  exact four_faces (good he hm 3) (good he hm 1) _ _ (by decide +kernel)

private theorem a2_5 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 4).pose 1 := by
  apply from_face (p:=(board t h 1)) (q:=(board t h 4)) (units hc h 4) true true
  exact four_faces (good he hm 1) (good he hm 4) _ _ (by decide +kernel)

private theorem a2_6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 5).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 5)) (q:=(board t h 1)) (units hc h 1) false true
  exact four_faces (good he hm 5) (good he hm 1) _ _ (by decide +kernel)

private theorem a2_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 6).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 6)) (q:=(board t h 1)) (units hc h 1) false true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 12,h,1,0⟩ ⟨t 2,t 3,1,0⟩ false true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel3]
  · change Face ⟨t 12,h,1,0⟩ ⟨t 2,t 3,1,0⟩ false true false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel3]
  · exact TileBox.face_sound (good he hm 6) (good he hm 1) false true true false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 6) (good he hm 1) false true true true (by decide +kernel)

private theorem a2_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 7).pose 1 := by
  apply from_face (p:=(board t h 1)) (q:=(board t h 7)) (units hc h 7) true true
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 1) (good he hm 7) true true false false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 1) (good he hm 7) true true false true (by decide +kernel)
  · change Face ⟨t 2,t 3,1,0⟩ ⟨t 13,t 14,t 23,t 24⟩ true true true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.tilted2]
  · exact TileBox.face_sound (good he hm 1) (good he hm 7) true true true true (by decide +kernel)

private theorem a2_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 1)) (units hc h 1) true true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 15,t 16,1,0⟩ ⟨t 2,t 3,1,0⟩ true true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel5]
  · exact TileBox.face_sound (good he hm 8) (good he hm 1) true true false true (by decide +kernel)
  · change Face ⟨t 15,t 16,1,0⟩ ⟨t 2,t 3,1,0⟩ true true true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel5]
  · exact TileBox.face_sound (good he hm 8) (good he hm 1) true true true true (by decide +kernel)

private theorem a2_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 1)) (units hc h 1) false true
  exact four_faces (good he hm 9) (good he hm 1) _ _ (by decide +kernel)

private theorem a2_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 1).pose (board t h 10).pose 1 := by
  apply from_face (p:=(board t h 1)) (q:=(board t h 10)) (units hc h 10) true true
  exact four_faces (good he hm 1) (good he hm 10) _ _ (by decide +kernel)

private theorem a3_4 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 3).pose 1 := by
  apply from_face (p:=(board t h 2)) (q:=(board t h 3)) (units hc h 3) false false
  exact four_faces (good he hm 2) (good he hm 3) _ _ (by decide +kernel)

private theorem a3_5 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 4).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 4)) (q:=(board t h 2)) (units hc h 2) false true
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 4) (good he hm 2) false true false false (by decide +kernel)
  · change Face ⟨t 8,t 9,t 23,t 24⟩ ⟨t 4,t 5,1,0⟩ false true false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.tilted1]
  · exact TileBox.face_sound (good he hm 4) (good he hm 2) false true true false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 4) (good he hm 2) false true true true (by decide +kernel)

private theorem a3_6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 5).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 5)) (q:=(board t h 2)) (units hc h 2) false true
  exact four_faces (good he hm 5) (good he hm 2) _ _ (by decide +kernel)

private theorem a3_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 6).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 6)) (q:=(board t h 2)) (units hc h 2) false true
  exact four_faces (good he hm 6) (good he hm 2) _ _ (by decide +kernel)

private theorem a3_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 7).pose 1 := by
  apply from_face (p:=(board t h 2)) (q:=(board t h 7)) (units hc h 7) false false
  exact four_faces (good he hm 2) (good he hm 7) _ _ (by decide +kernel)

private theorem a3_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 2)) (units hc h 2) true true
  exact four_faces (good he hm 8) (good he hm 2) _ _ (by decide +kernel)

private theorem a3_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 2)) (units hc h 2) false true
  exact four_faces (good he hm 9) (good he hm 2) _ _ (by decide +kernel)

private theorem a3_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 2).pose (board t h 10).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 10)) (q:=(board t h 2)) (units hc h 2) false true
  exact four_faces (good he hm 10) (good he hm 2) _ _ (by decide +kernel)

private theorem a4_5 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 4).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 4)) (q:=(board t h 3)) (units hc h 3) false false
  exact four_faces (good he hm 4) (good he hm 3) _ _ (by decide +kernel)

private theorem a4_6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 5).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 5)) (q:=(board t h 3)) (units hc h 3) true true
  exact four_faces (good he hm 5) (good he hm 3) _ _ (by decide +kernel)

private theorem a4_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 6).pose 1 := by
  apply from_face (p:=(board t h 3)) (q:=(board t h 6)) (units hc h 6) false true
  exact four_faces (good he hm 3) (good he hm 6) _ _ (by decide +kernel)

private theorem a4_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 7).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 7)) (q:=(board t h 3)) (units hc h 3) false false
  exact four_faces (good he hm 7) (good he hm 3) _ _ (by decide +kernel)

private theorem a4_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 8).pose 1 := by
  apply from_face (p:=(board t h 3)) (q:=(board t h 8)) (units hc h 8) false true
  exact four_faces (good he hm 3) (good he hm 8) _ _ (by decide +kernel)

private theorem a4_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 3)) (units hc h 3) true true
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 9) (good he hm 3) true true false false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 9) (good he hm 3) true true false true (by decide +kernel)
  · change Face ⟨t 17,t 18,1,0⟩ ⟨t 6,t 7,t 21,t 22⟩ true true true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.tilted3]
  · exact TileBox.face_sound (good he hm 9) (good he hm 3) true true true true (by decide +kernel)

private theorem a4_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 3).pose (board t h 10).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 10)) (q:=(board t h 3)) (units hc h 3) true false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 10) (good he hm 3) true false false false (by decide +kernel)
  · change Face ⟨t 19,t 20,t 21,t 22⟩ ⟨t 6,t 7,t 21,t 22⟩ true false false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel9,hc.unitA]
  · exact TileBox.face_sound (good he hm 10) (good he hm 3) true false true false (by decide +kernel)
  · change Face ⟨t 19,t 20,t 21,t 22⟩ ⟨t 6,t 7,t 21,t 22⟩ true false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel9,hc.unitA]

private theorem a5_6 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 5).pose 1 := by
  apply from_face (p:=(board t h 4)) (q:=(board t h 5)) (units hc h 5) true false
  exact four_faces (good he hm 4) (good he hm 5) _ _ (by decide +kernel)

private theorem a5_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 6).pose 1 := by
  apply from_face (p:=(board t h 4)) (q:=(board t h 6)) (units hc h 6) true false
  exact four_faces (good he hm 4) (good he hm 6) _ _ (by decide +kernel)

private theorem a5_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 7).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 7)) (q:=(board t h 4)) (units hc h 4) true true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 13,t 14,t 23,t 24⟩ ⟨t 8,t 9,t 23,t 24⟩ true true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel4,hc.unitB]
  · exact TileBox.face_sound (good he hm 7) (good he hm 4) true true false true (by decide +kernel)
  · change Face ⟨t 13,t 14,t 23,t 24⟩ ⟨t 8,t 9,t 23,t 24⟩ true true true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel4,hc.unitB]
  · exact TileBox.face_sound (good he hm 7) (good he hm 4) true true true true (by decide +kernel)

private theorem a5_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 4)) (units hc h 4) true true
  exact four_faces (good he hm 8) (good he hm 4) _ _ (by decide +kernel)

private theorem a5_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 9).pose 1 := by
  apply from_face (p:=(board t h 4)) (q:=(board t h 9)) (units hc h 9) true false
  exact four_faces (good he hm 4) (good he hm 9) _ _ (by decide +kernel)

private theorem a5_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 4).pose (board t h 10).pose 1 := by
  apply from_face (p:=(board t h 4)) (q:=(board t h 10)) (units hc h 10) false false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 4) (good he hm 10) false false false false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 4) (good he hm 10) false false false true (by decide +kernel)
  · exact TileBox.face_sound (good he hm 4) (good he hm 10) false false true false (by decide +kernel)
  · change Face ⟨t 8,t 9,t 23,t 24⟩ ⟨t 19,t 20,t 21,t 22⟩ false false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.tilted4]

private theorem a6_7 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 5).pose (board t h 6).pose 1 := by
  apply from_face (p:=(board t h 5)) (q:=(board t h 6)) (units hc h 6) true true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 10,t 11,1,0⟩ ⟨t 12,h,1,0⟩ true true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [show t 11 + 1 ≤ h from hm.1]
  · exact TileBox.face_sound (good he hm 5) (good he hm 6) true true false true (by decide +kernel)
  · change Face ⟨t 10,t 11,1,0⟩ ⟨t 12,h,1,0⟩ true true true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [show t 11 + 1 ≤ h from hm.1]
  · exact TileBox.face_sound (good he hm 5) (good he hm 6) true true true true (by decide +kernel)

private theorem a6_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 5).pose (board t h 7).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 7)) (q:=(board t h 5)) (units hc h 5) true false
  exact four_faces (good he hm 7) (good he hm 5) _ _ (by decide +kernel)

private theorem a6_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 5).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 5)) (units hc h 5) false false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 8) (good he hm 5) false false false false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 8) (good he hm 5) false false false true (by decide +kernel)
  · change Face ⟨t 15,t 16,1,0⟩ ⟨t 10,t 11,1,0⟩ false false true false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel6]
  · change Face ⟨t 15,t 16,1,0⟩ ⟨t 10,t 11,1,0⟩ false false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel6]

private theorem a6_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 5).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 5)) (units hc h 5) true false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 9) (good he hm 5) true false false false (by decide +kernel)
  · change Face ⟨t 17,t 18,1,0⟩ ⟨t 10,t 11,1,0⟩ true false false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel7]
  · exact TileBox.face_sound (good he hm 9) (good he hm 5) true false true false (by decide +kernel)
  · change Face ⟨t 17,t 18,1,0⟩ ⟨t 10,t 11,1,0⟩ true false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel7]

private theorem a6_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 5).pose (board t h 10).pose 1 := by
  apply from_face (p:=(board t h 5)) (q:=(board t h 10)) (units hc h 10) true true
  exact four_faces (good he hm 5) (good he hm 10) _ _ (by decide +kernel)

private theorem a7_8 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 6).pose (board t h 7).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 7)) (q:=(board t h 6)) (units hc h 6) true false
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 7) (good he hm 6) true false false false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 7) (good he hm 6) true false false true (by decide +kernel)
  · exact TileBox.face_sound (good he hm 7) (good he hm 6) true false true false (by decide +kernel)
  · change Face ⟨t 13,t 14,t 23,t 24⟩ ⟨t 12,h,1,0⟩ true false true true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [roof he hm]

private theorem a7_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 6).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 6)) (units hc h 6) true true
  exact four_faces (good he hm 8) (good he hm 6) _ _ (by decide +kernel)

private theorem a7_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 6).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 6)) (units hc h 6) false true
  intro s v
  cases s <;> cases v
  · change Face ⟨t 17,t 18,1,0⟩ ⟨t 12,h,1,0⟩ false true false false
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel8]
  · change Face ⟨t 17,t 18,1,0⟩ ⟨t 12,h,1,0⟩ false true false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.parallel8]
  · exact TileBox.face_sound (good he hm 9) (good he hm 6) false true true false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 9) (good he hm 6) false true true true (by decide +kernel)

private theorem a7_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 6).pose (board t h 10).pose 1 := by
  apply from_face (p:=(board t h 6)) (q:=(board t h 10)) (units hc h 10) true true
  exact four_faces (good he hm 6) (good he hm 10) _ _ (by decide +kernel)

private theorem a8_9 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 7).pose (board t h 8).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 8)) (q:=(board t h 7)) (units hc h 7) true true
  exact four_faces (good he hm 8) (good he hm 7) _ _ (by decide +kernel)

private theorem a8_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 7).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 7)) (units hc h 7) false true
  exact four_faces (good he hm 9) (good he hm 7) _ _ (by decide +kernel)

private theorem a8_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 7).pose (board t h 10).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 10)) (q:=(board t h 7)) (units hc h 7) false true
  intro s v
  cases s <;> cases v
  · exact TileBox.face_sound (good he hm 10) (good he hm 7) false true false false (by decide +kernel)
  · change Face ⟨t 19,t 20,t 21,t 22⟩ ⟨t 13,t 14,t 23,t 24⟩ false true false true
    norm_num [Face,Tile.normalX,Tile.normalY,Tile.cx,Tile.cy,sn]
    linarith only [hc.tilted5]
  · exact TileBox.face_sound (good he hm 10) (good he hm 7) false true true false (by decide +kernel)
  · exact TileBox.face_sound (good he hm 10) (good he hm 7) false true true true (by decide +kernel)

private theorem a9_10 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 8).pose (board t h 9).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 9)) (q:=(board t h 8)) (units hc h 8) false true
  exact four_faces (good he hm 9) (good he hm 8) _ _ (by decide +kernel)

private theorem a9_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 8).pose (board t h 10).pose 1 := by
  apply from_face (p:=(board t h 8)) (q:=(board t h 10)) (units hc h 10) true true
  exact four_faces (good he hm 8) (good he hm 10) _ _ (by decide +kernel)

private theorem a10_11 (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    apart (board t h 9).pose (board t h 10).pose 1 := by
  apply swap_apart
  apply from_face (p:=(board t h 10)) (q:=(board t h 9)) (units hc h 9) true false
  exact four_faces (good he hm 10) (good he hm 9) _ _ (by decide +kernel)

theorem all_pairs (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) (i j : Fin 11)
    (hij : i < j) : apart (board t h i).pose (board t h j).pose 1 := by
  fin_cases i <;> fin_cases j
  · exact (by decide : ¬ ((0 : Fin 11) < 0)) hij |>.elim
  · exact a1_2 he hc hm
  · exact a1_3 he hc hm
  · exact a1_4 he hc hm
  · exact a1_5 he hc hm
  · exact a1_6 he hc hm
  · exact a1_7 he hc hm
  · exact a1_8 he hc hm
  · exact a1_9 he hc hm
  · exact a1_10 he hc hm
  · exact a1_11 he hc hm
  · exact (by decide : ¬ ((1 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((1 : Fin 11) < 1)) hij |>.elim
  · exact a2_3 he hc hm
  · exact a2_4 he hc hm
  · exact a2_5 he hc hm
  · exact a2_6 he hc hm
  · exact a2_7 he hc hm
  · exact a2_8 he hc hm
  · exact a2_9 he hc hm
  · exact a2_10 he hc hm
  · exact a2_11 he hc hm
  · exact (by decide : ¬ ((2 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((2 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((2 : Fin 11) < 2)) hij |>.elim
  · exact a3_4 he hc hm
  · exact a3_5 he hc hm
  · exact a3_6 he hc hm
  · exact a3_7 he hc hm
  · exact a3_8 he hc hm
  · exact a3_9 he hc hm
  · exact a3_10 he hc hm
  · exact a3_11 he hc hm
  · exact (by decide : ¬ ((3 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((3 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((3 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((3 : Fin 11) < 3)) hij |>.elim
  · exact a4_5 he hc hm
  · exact a4_6 he hc hm
  · exact a4_7 he hc hm
  · exact a4_8 he hc hm
  · exact a4_9 he hc hm
  · exact a4_10 he hc hm
  · exact a4_11 he hc hm
  · exact (by decide : ¬ ((4 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((4 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((4 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((4 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((4 : Fin 11) < 4)) hij |>.elim
  · exact a5_6 he hc hm
  · exact a5_7 he hc hm
  · exact a5_8 he hc hm
  · exact a5_9 he hc hm
  · exact a5_10 he hc hm
  · exact a5_11 he hc hm
  · exact (by decide : ¬ ((5 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((5 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((5 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((5 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((5 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((5 : Fin 11) < 5)) hij |>.elim
  · exact a6_7 he hc hm
  · exact a6_8 he hc hm
  · exact a6_9 he hc hm
  · exact a6_10 he hc hm
  · exact a6_11 he hc hm
  · exact (by decide : ¬ ((6 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 5)) hij |>.elim
  · exact (by decide : ¬ ((6 : Fin 11) < 6)) hij |>.elim
  · exact a7_8 he hc hm
  · exact a7_9 he hc hm
  · exact a7_10 he hc hm
  · exact a7_11 he hc hm
  · exact (by decide : ¬ ((7 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 5)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 6)) hij |>.elim
  · exact (by decide : ¬ ((7 : Fin 11) < 7)) hij |>.elim
  · exact a8_9 he hc hm
  · exact a8_10 he hc hm
  · exact a8_11 he hc hm
  · exact (by decide : ¬ ((8 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 5)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 6)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 7)) hij |>.elim
  · exact (by decide : ¬ ((8 : Fin 11) < 8)) hij |>.elim
  · exact a9_10 he hc hm
  · exact a9_11 he hc hm
  · exact (by decide : ¬ ((9 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 5)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 6)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 7)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 8)) hij |>.elim
  · exact (by decide : ¬ ((9 : Fin 11) < 9)) hij |>.elim
  · exact a10_11 he hc hm
  · exact (by decide : ¬ ((10 : Fin 11) < 0)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 1)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 2)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 3)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 4)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 5)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 6)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 7)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 8)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 9)) hij |>.elim
  · exact (by decide : ¬ ((10 : Fin 11) < 10)) hij |>.elim

theorem family (he : Enclosed t) (hc : Contacts t) (hm : Moving t h) :
    Packing (fun i => (board t h i).pose) 1 (t 25) := by
  have hr := coord he 25
  have h1 : (0:ℝ) ≤ (box 25).l := by exact_mod_cast (show (0:ℤ) ≤ (box 25).l by decide +kernel)
  have hz : 0 ≤ t 25 := nonneg_of_mul_nonneg_right (h1.trans hr.1) scale_pos
  refine ⟨hz,fun i => units hc h i,fun i => from_walls (units hc h i) (all_walls he hc hm i),?_⟩
  intro i j hne
  rcases hne.lt_or_gt with lt|gt
  · exact all_pairs he hc hm i j lt
  · exact swap_apart (all_pairs he hc hm j i gt)

end ElevenRoot
