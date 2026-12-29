module
public import ShortNarrow
public import ShortRelax
public import ShortPlusData

@[expose] public section
/-! ## A short-sector localization theorem

The input angles are real lifts. In a cyclic list indexed from zero,
the anchor A is the outer square at index seven with one turn subtracted.
The squares B and C are at indices zero and one. The parameter α sets
the common frame for the two output estimates.
-/
namespace ElevenPilot.Short.Plus
open Twelve Real
open Narrow (Sector lowerPrice upperPrice)
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

structure Input (A T : Square) (α : ℝ) : Prop where
  ax : 15225/10000 ≤ A.a
  ay : 389/1000 ≤ A.b
  ay' : A.b ≤ 400/1000
  tx : 537/1000 ≤ T.a
  tx' : T.a ≤ 5445/10000
  ty : 45/100 ≤ T.b
  ty' : T.b ≤ 50/100
  lower : -17/4000 ≤ lowerPrice A α
  upper : upperPrice T α ≤ 17/4000
  gap : upperPrice T α - lowerPrice A α ≤ 11/8000

variable {A B C T : Square} {α : ℝ}

private theorem anchor_holds (w : inWall A) (n : Normalized A) (h : Input A T α) :
    anchor.Holds A := by
  let W : Strip := ⟨389000,400000,1522500,1522500,1527554,1522676⟩
  have ok : upperCheck W 2023770 897530 = true := by decide +kernel
  have l : (W.y:ℝ)≤localY A := by norm_num [W,localY]; linarith only [h.ay]
  have r : localY A≤W.z := by norm_num [W,localY]; linarith only [h.ay']
  obtain ⟨u,v,hu,hv,p,y⟩ := weights (by norm_num [W] : W.y<W.z) l r
  have x : u*W.a+v*W.b ≤ localX A := by
    norm_num [W,localX]
    linarith only [p,h.ax]
  have hz : W.Has (localX A) (localY A) := ⟨u,v,hu,hv,p,y,x,upper_bound hu hv p y w ok⟩
  exact holds n (Strip.encloses hz) anchor_check

private theorem inner_holds (h : Input A T α) : Enclosed inner.body T ∧ wide T := by
  constructor
  · exact box_fits (a:=450000) (b:=500000) (c:=537000) (d:=544500) (by decide)
      (by norm_num [localY]; linarith only [h.ty])
      (by norm_num [localY]; linarith only [h.ty'])
      (by norm_num [localX]; linarith only [h.tx])
      (by norm_num [localX]; linarith only [h.tx'])
  · rw [wide,abs_le,abs_le,localX,localY]
    exact ⟨⟨by linarith only [h.tx],by linarith only [h.tx']⟩,
      ⟨by linarith only [h.ty],by linarith only [h.ty']⟩⟩

private theorem start (abValid : ab.Valid 0 58) {i : ℕ} (s : Sector A B C T) (h : Input A T α) (hi : i<2*29)
    (p : (column bPatch i).Holds B) :
    lowerPrice A α + (column bPatch i).arrive.rate B-1/8000 ≤ B.θ-α-π/2 := by
  have ha := anchor_holds s.wa s.na h
  have g := outer_tick ha p s.na s.nb s.oa s.ob s.sab s.dab
  have e := Edge.Valid.run (E:=ab) (n:=1) (i:=0) (j:=i) abValid (by decide)
    hi ha.1 p.1 (broad s.na) (broad s.nb) s.sab g
  change anchor.leave.rate A + (column bPatch i).arrive.rate B +
    ((157067133:ℤ):ℝ)/10^8 ≤ B.θ-A.θ at e
  have y : anchor.leave.rate A=94/100*(A.b-397530/1000000) := by
    norm_num [anchor,Price.rate,Price.plane,localY]; ring
  rw [y] at e
  push_cast at e
  unfold lowerPrice
  linarith only [e,pi_lt_d20]

private theorem middle (bcValid : bc.Valid 0 3480) {i j : ℕ} (s : Sector A B C T)
    (hi : i<2*29) (hj : j<2*30) (p : (column bPatch i).Holds B)
    (q : (column cPatch j).Holds C) :
    (column bPatch i).leave.rate B+(column cPatch j).arrive.rate C-1/8000 ≤ C.θ-B.θ := by
  have g := outer_tick p q s.nb s.nc s.ob s.oc s.sbc s.dbc
  have e := Edge.Valid.run (E:=bc) (n:=58) (i:=i) (j:=j) bcValid hi
    hj p.1 q.1 (broad s.nb) (broad s.nc) s.sbc g
  change (column bPatch i).leave.rate B + (column cPatch j).arrive.rate C +
    ((-12500:ℤ):ℝ)/10^8 ≤ C.θ-B.θ at e
  push_cast at e
  linarith only [e]

private theorem finish (ctValid : ct.Valid 0 60) {j : ℕ} (s : Sector A B C T) (h : Input A T α) (hj : j<2*30)
    (p : (column cPatch j).Holds C) :
    C.θ-α-π/2 ≤ upperPrice T α - (column cPatch j).leave.rate C+1/8000 := by
  have e := last s.nc s.oc s.it s.sct s.dct (by linarith only [h.tx])
    (by linarith only [h.tx']) (by linarith only [h.ty]) (by linarith only [h.ty'])
  have g : degrees ((column cPatch j).first-672+0) ≤ T.θ-C.θ := by
    rw [add_zero,degrees_sub]
    unfold direction at e
    linarith only [e,p.2.1]
  obtain ⟨ht,wt⟩ := inner_holds h
  have k := Edge.Valid.run (E:=ct) (n:=60) (i:=j) (j:=0) ctValid hj
    (by decide) p.1 ht (broad s.nc) wt s.sct g
  change (column cPatch j).leave.rate C + inner.arrive.rate T +
    ((-12500:ℤ):ℝ)/10^8 ≤ T.θ-C.θ at k
  have y : inner.arrive.rate T=13409/10000*T.a-72433273/100000000 := by
    norm_num [inner,Price.rate,Price.plane,localX]; ring
  rw [y] at k
  push_cast at k
  unfold upperPrice
  linarith only [k]

theorem bands (f : ab.Valid 0 58) (g : bc.Valid 0 3480) (k : ct.Valid 0 60)
    (s : Sector A B C T) (h : Input A T α) :
    ∃ P Q : Site, Located bStar P B ∧ Located cStar Q C ∧
      lowerPrice A α+P.arrive.rate B-1/8000 ≤ B.θ-α-π/2 ∧
      P.leave.rate B+Q.arrive.rate C-1/8000 ≤ C.θ-B.θ ∧
      C.θ-α-π/2 ≤ upperPrice T α-Q.leave.rate C+1/8000 := by
  obtain ⟨i,hi,p⟩ := complete bCover s.nb s.ob s.wb
  obtain ⟨j,hj,q⟩ := complete cCover s.nc s.oc s.wc
  exact ⟨column bPatch i,column cPatch j,p.2,q.2,
    start f s h hi p.1,middle g s hi hj p.1 q.1,finish k s h hj q.1⟩

theorem locate (f : ab.Valid 0 58) (g : bc.Valid 0 3480) (k : ct.Valid 0 60)
    (s : Sector A B C T) (h : Input A T α) :
    Relaxed.Near bStar B α ∧ Relaxed.Near cStar C α := by
  obtain ⟨P,Q,p,q,a,b,c⟩ := bands f g k s h
  exact Relaxed.both p q
    (by norm_num [bStar,Vertex.X]) (by norm_num [bStar,Vertex.Y])
    (by norm_num [cStar,Vertex.X]) (by norm_num [cStar,Vertex.Y])
    a b c h.lower h.upper h.gap

end
end ElevenPilot.Short.Plus
