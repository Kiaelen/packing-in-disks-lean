module
public import LinearRows

@[expose] public section
/- Two material points on each flat contact, away from both ends.
Their common longitudinal coordinate is fixed in world coordinates. -/
namespace LocalEleven
open ElevenRoot SquareGrid
noncomputable section
set_option maxHeartbeats 2000000
variable {p q : Tile} {d e : Motion} {m : ℝ}

def along (u v : ℝ) (w : Tile) (a : ℤ) : ℝ :=
  2*((a:ℝ)/10000000-(u*w.y-v*w.x))

theorem offset_from_axis {a b : ℝ} (k f : Bool)
    (hn : q.normalX k f*a+q.normalY k f*b = -1)
    (ht : |q.normalX k f*b-q.normalY k f*a| ≤ 98/100) : Offset q a b := by
  rw [abs_le] at ht
  simp only [Offset,abs_le]
  cases k <;> cases f <;> norm_num [Tile.normalX,Tile.normalY,sn] at hn ht <;>
    constructor <;> constructor <;> linarith only [hn,ht]

theorem flat_row (hd : d.Small m) (he : e.Small m) (hp : p.Unit) (hq : q.Unit)
    (dis : apart (d.act p).pose (e.act q).pose 1)
    (k f : Bool) (w : ℤ)
    (hu : p.normalX k f = q.normalX k f) (hv : p.normalY k f = q.normalY k f)
    (hn : p.normalX k f*(q.x-p.x)+p.normalY k f*(q.y-p.y)=1)
    (ht : |along (p.normalX k f) (p.normalY k f) p w| ≤ 98/100)
    (hs : |along (p.normalX k f) (p.normalY k f) q w| ≤ 98/100)
    {i j r l : ℤ} (hi : Near i (2*p.normalX k f)) (hj : Near j (2*p.normalY k f))
    (hr : Near r (along (p.normalX k f) (p.normalY k f) p w))
    (hl : Near l (-along (p.normalX k f) (p.normalY k f) q w) ∨ e.s=0) :
    -(E:ℝ)*m ≤ (i:ℝ)*(e.dx-d.dx)+j*(e.dy-d.dy)+r*d.s+l*e.s := by
  let u := p.normalX k f
  let v := p.normalY k f
  let a := -u-v*along u v q w
  let b := -v+u*along u v q w
  have h0 : u^2+v^2=1 := axes_unit hp k f
  have h1 : u*a+v*b = -1 := by unfold a b; linear_combination -h0
  have h2 : u*b-v*a = along u v q w := by
    unfold a b
    linear_combination along u v q w * h0
  have o : Offset q a b := by
    apply offset_from_axis k f
    · rw [← hu,← hv]
      exact h1
    · rw [← hu,← hv,h2]
      exact hs
  have h3 : u*gapX p q a+v*gapY p q b=1 := by
    change u*(q.x-p.x)+v*(q.y-p.y)=1 at hn
    unfold gapX gapY
    linarith only [hn,h1]
  have h4 : u*gapY p q b-v*gapX p q a=along u v p w := by
    unfold along at *
    unfold gapX gapY
    linarith only [h2]
  have h5 : |u*gapY p q b-v*gapX p q a| ≤ 98/100 := h4.symm ▸ ht
  have H := necessary hd he hp hq dis k f o h3 h5
  refine rounded_pair hd he H hi hj ?_ ?_
  · rw [h4]
    exact hr
  · rw [show p.normalY k f*a-p.normalX k f*b = -along u v q w by
      change v*a-u*b = _
      linarith only [h2]]
    exact hl

end
end LocalEleven
