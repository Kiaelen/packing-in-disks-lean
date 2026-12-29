module
public import LocalWalls
public import LocalFlats
public import LocalTilts
public import LocalCone

@[expose] public section
namespace LocalEleven
open ElevenRoot SquareGrid Quadratic
noncomputable section
set_option maxHeartbeats 2500000

variable {t : Vec 26} {h r : ℝ} {ds : Moves}

theorem Trial.cone (z : Trial t h ds) :
    ∀ i, -(E:ℝ)*size ds ≤ Cone.dot (A i) (vecMove ds) := by
  intro i
  fin_cases i
  · exact row0 z
  · exact row1 z
  · exact row2 z
  · exact row3 z
  · exact row4 z
  · exact row5 z
  · exact row6 z
  · exact row7 z
  · exact row8 z
  · exact row9 z
  · exact row10 z
  · exact row11 z
  · exact row12 z
  · exact row13 z
  · exact row14 z
  · exact row15 z
  · exact row16 z
  · exact row17 z
  · exact row18 z
  · exact row19 z
  · exact row20 z
  · exact row21 z
  · exact row22 z
  · exact row23 z
  · exact row24 z
  · exact row25 z
  · exact row26 z
  · exact row27 z
  · exact row28 z
  · exact row29 z
  · exact row30 z
  · exact row31 z
  · exact row32 z

theorem Trial.rigid (z : Trial t h ds) : ∀ i, ds i = idle := by
  have hv := annihilate _ z.cone
  have hh : size ds = 0 := by rw [size,hv,dist_self]
  intro i
  exact (hh ▸ z.small i : (ds i).Small 0).zero

theorem expand {n : ℕ} {Q : Fin n → Pose} {a b : ℝ}
    (p : Packing Q 1 a) (h : a ≤ b) : Packing Q 1 b := by
  exact ⟨p.1.trans h,p.2.1,fun i z hz => (p.2.2.1 i z hz).trans
    (pow_le_pow_left₀ p.1 h 2),p.2.2.2⟩

theorem touch (hc : Contacts t)
    (pack : Packing (layout t h) 1 r) : t 25 ≤ r := by
  have a := (corner_offset (units hc h 0) true false).closed
  have b := pack.2.2.1 0 _ a
  change ((t 0 + (sn true*1-sn false*0)/2)^2 +
    (t 1 + (sn true*0+sn false*1)/2)^2) ≤ r^2 at b
  norm_num [sn] at b
  nlinarith only [hc.wall1,b,pack.1]

theorem no_motion (he : Enclosed t) (hc : Contacts t) (hh : Height h)
    (ok : ∀ i, (ds i).Valid) (hz : (ds 6).dy = 0) (hs : (ds 6).s = 0)
    (lim : size ds ≤ 1/10000) (le : r ≤ t 25) (p : Packing (moved t h ds) 1 r) :
    (∀ i, ds i = idle) ∧ r = t 25 ∧ Moving t h := by
  have z : Trial t h ds :=
    ⟨he,hc,hh,hs,control ok hz hs lim,expand p le⟩
  have hf : moved t h ds = layout t h := by
    funext i
    simp [moved,z.rigid,idle,Motion.act,layout]
  rw [hf] at p
  exact ⟨z.rigid,le.antisymm (touch hc p),(slider_iff he hc).mp (expand p le)⟩

end
end LocalEleven
