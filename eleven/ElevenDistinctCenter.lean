module
public import ElevenTransport
@[expose] public section

/-!
# Congruent open squares have corresponding geometric centers
-/
namespace ElevenRoot
open Quadratic SquareGrid
noncomputable section
set_option maxHeartbeats 220000

def tileMid (p : Tile) : Point := (p.x,p.y)
private def opposite (w z : Point) : Point := (2*w.1-z.1,2*w.2-z.2)

private theorem opposite_frame (p : Pose) (w z : Point) :
    X p (opposite w z) = 2*X p w-X p z ∧
    Y p (opposite w z) = 2*Y p w-Y p z := by
  simp only [opposite,X,Y]
  constructor <;> ring

private theorem opposite_inside (p : Tile) (z : Point) (h : inside p.pose 1 z) :
    inside p.pose 1 (opposite (tileMid p) z) := by
  rw [inside,(opposite_frame _ _ _).1,(opposite_frame _ _ _).2]
  change |2*p.pose.a-X p.pose z-p.pose.a| < 1/2 ∧
    |2*p.pose.b-Y p.pose z-p.pose.b| < 1/2
  have e (a b : ℝ) : |2*a-b-a| = |b-a| := by
    rw [show 2*a-b-a = -(b-a) by ring,abs_neg]
  rwa [e,e]

private theorem opposite_place (α : ℝ) (b : Bool) (w z : Point) :
    place α b (opposite w z) = opposite (place α b w) (place α b z) := by
  cases b <;> simp [place,flipPoint,opposite] <;> constructor <;> ring

private theorem fixed_axis {v a : ℝ}
    (h : ∀ d : ℝ, |d-a| < 1/2 → |2*v-d-a| < 1/2) : v = a := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (h a (by norm_num))
  rcases lt_trichotomy v a with e|e|e
  · have hj := (abs_lt.mp (h (v+1/2) (abs_lt.mpr ⟨by linarith,by linarith⟩))).1
    linarith
  · exact e
  · have hj := (abs_lt.mp (h (v-1/2) (abs_lt.mpr ⟨by linarith,by linarith⟩))).2
    linarith

private theorem fixed_mid {p : Tile} (hp : p.Unit) (w : Point)
    (h : ∀ z, inside p.pose 1 z → inside p.pose 1 (opposite w z)) : w = tileMid p := by
  have hv : valid p.pose := hp
  have hx : X p.pose w = p.pose.a := by
    apply fixed_axis
    intro d hd
    let z := world p.pose d p.pose.b
    have hz : inside p.pose 1 z := by
      rw [inside,(frame_world hv _ _).1,(frame_world hv _ _).2]
      exact ⟨hd,by norm_num⟩
    have hb := (h z hz).1
    rwa [(opposite_frame _ _ _).1,(frame_world hv _ _).1] at hb
  have hy : Y p.pose w = p.pose.b := by
    apply fixed_axis
    intro d hd
    let z := world p.pose p.pose.a d
    have hz : inside p.pose 1 z := by
      rw [inside,(frame_world hv _ _).1,(frame_world hv _ _).2]
      exact ⟨by norm_num,hd⟩
    have hb := (h z hz).2
    rwa [(opposite_frame _ _ _).2,(frame_world hv _ _).2] at hb
  rw [← world_frame hv w,hx,hy]
  exact world_frame hv (tileMid p)

theorem tileMid_radius {p q : Tile} (hp : p.Unit) {α : ℝ} {b : Bool}
    (e : ∀ z, inside p.pose 1 (place α b z) ↔ inside q.pose 1 z) :
    Twelve.norm2 (tileMid p) = Twelve.norm2 (tileMid q) := by
  have hw : place α b (tileMid q) = tileMid p := by
    apply fixed_mid hp
    intro z hz
    obtain ⟨y,rfl⟩ := place_onto α b z
    rw [← opposite_place]
    exact (e _).mpr (opposite_inside q y ((e _).mp hz))
  rw [← hw,place_norm]


end
end ElevenRoot
