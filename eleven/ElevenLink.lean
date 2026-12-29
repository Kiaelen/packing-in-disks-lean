module
public import ElevenFramesMap
public import LocalEleven
@[expose] public section

/-!
# Connecting a coordinate estimate with the local rigidity theorem

The slider height in the reference configuration is taken from the
actual packing. No bound on its height enters the hypothesis.
-/
namespace ElevenPilot
open Real Twelve LocalEleven ElevenRoot Quadratic
noncomputable section
set_option maxHeartbeats 2400000

def delta (p q : Tile) : Motion :=
  ⟨q.x-p.x,q.y-p.y,p.u*q.u+p.v*q.v,p.u*q.v-p.v*q.u⟩

theorem delta_unit {p q : Tile} (a : p.Unit) (b : q.Unit) :
    (delta p q).c^2+(delta p q).s^2 = 1 := by
  simp only [delta]
  unfold Tile.Unit at a b
  linear_combination (q.u^2+q.v^2)*a+b

theorem delta_act {p : Tile} (a : p.Unit) (q : Tile) : (delta p q).act p = q := by
  unfold Tile.Unit at a
  simp only [Motion.act,delta,add_sub_cancel]
  rw [← show Tile.mk q.x q.y q.u q.v = q by rfl] -- coordinate identity
  simp only
  congr 1
  · linear_combination q.u * a
  · linear_combination q.v * a

/-- Four scalar tests at a single site. -/
structure Near (p q : Tile) : Prop where
  x : |q.x-p.x| ≤ 1/32
  y : |q.y-p.y| ≤ 1/32
  co : 0 ≤ p.u*q.u+p.v*q.v
  sn : |p.u*q.v-p.v*q.u| ≤ 1/32

def WithinChart (t : Vec 26) (B : Fin 11 → Tile) : Prop :=
  ∀ i, Near (board t (B 6).y i) (B i)

theorem chart_rigid {t : Vec 26} (he : Enclosed t) (hc : Contacts t)
    {B : Fin 11 → Tile} (hu : ∀ i, (B i).Unit) (hs : (B 6).v = 0)
    {r : ℝ} (hr : r ≤ t 25) (hp : SquareGrid.Packing (Tile.pose ∘ B) 1 r)
    (hn : WithinChart t B) :
    r = t 25 ∧ Moving t (B 6).y ∧ B = board t (B 6).y := by
  let h := (B 6).y
  let D : Moves := fun i => delta (board t h i) (B i)
  have ha (i) : (D i).act (board t h i) = B i := delta_act (units hc h i) _
  have hw : Within D := by
    refine ⟨fun i => ⟨delta_unit (units hc h i) (hu i),(hn i).co⟩,
      fun i => (hn i).x,fun i => (hn i).y,fun i => (hn i).sn,?_,?_⟩
    · exact sub_self h
    · change 1*(B 6).v-0*(B 6).u = 0
      simp [hs]
  have heq : moved t h D = Tile.pose ∘ B := by
    funext i; simp only [moved,ha,Function.comp_apply]
  obtain ⟨hz,hr',hb⟩ := rigidity he hc hw hr (heq.symm ▸ hp : SquareGrid.Packing (moved t h D) 1 r)
  refine ⟨hr',hb,?_⟩
  funext i
  have h0 := ha i
  rw [hz] at h0
  simpa [Motion.act,idle,h] using h0.symm

variable {x : Vec 26} {q t u : Square} {Q : Fin 11 → Square} {O : Fin 8 → Square} {r : ℝ}

theorem from_chart (he : Enclosed x) (hc : Contacts x) (hp : Twelve.Packing Q (r^2))
    (hr : 0 ≤ r) (hr' : r ≤ x 25) (h : ThreeCore q t u O (r^2) 2 3 3)
    (ho : Source Q q t u O) (flip : Bool) (hn : WithinChart x (realized flip q t u O)) :
    r = x 25 ∧ InFamily x (asPose ∘ Q) := by
  let B := realized flip q t u O
  have hu (i) : (B i).Unit := fromSeats_unit _ _
  have hs : (B 6).v = 0 := by simp only [B,realized,slider_fixed]
  have heq := recovered h ho flip
  have hb := heq.pull hu ((asPose_packed Q r).mpr ⟨hr,hp⟩)
  obtain ⟨a,b,c⟩ := chart_rigid he hc hu hs hr' hb hn
  refine ⟨a,fun i => valid_asPose _,(B 6).y,b.1,b.2,?_⟩
  change Congruent _ (Tile.pose ∘ board x (B 6).y)
  rwa [← c]

end
end ElevenPilot
