module
public import ElevenAssembly
public import StableFine
public import SignedRange

@[expose] public section

/-! ## Uniform linear control of packings near the threshold -/
namespace ElevenRoot
open Real Quadratic SquareGrid
noncomputable section

/-- Compare the other ten tiles to the model in the frame of tile seven.
The latter has its own height, which may lie slightly beyond the optimal
interval. The comparison angles are in radians. -/
def CloseTo (t : Vec 26) (r : ℝ) (f : Fin 11 → Pose) : Prop :=
  let D := (r^2-(t 25)^2)/(2*t 25)
  ∃ B : Fin 11 → Tile, Congruent f (Tile.pose ∘ B) ∧
    Packing (Tile.pose ∘ B) 1 r ∧ (B 6).u = 1 ∧ (B 6).v = 0 ∧
    (∀ i, let p := board t (B 6).y i
          |(B i).x-p.x| ≤ 201*D ∧ |(B i).y-p.y| ≤ 201*D ∧
          ∃ α : ℝ, |α| ≤ 201*D ∧
            p.u*(B i).u+p.v*(B i).v = cos α ∧ p.u*(B i).v-p.v*(B i).u = sin α) ∧
    bottom t - 402*D ≤ (B 6).y ∧ (B 6).y ≤ top t + 402*D

end
end ElevenRoot

namespace ElevenPilot
open Real Twelve Quadratic ElevenRoot SquareGrid LocalEleven
noncomputable section
set_option maxHeartbeats 4000000
variable {t : Vec 26} {r : ℝ} {f : Fin 11 → Pose}

theorem stable_chart (cert : Affine.All) (he : Enclosed t) (hc : Contacts t)
    {B : Fin 11 → Tile} (hu : ∀ i, (B i).Unit) (ha : (B 6).u = 1)
    (hs : (B 6).v = 0) (hr : t 25 ≤ r) (hcap : r ≤ SearchCap)
    (hcon : Congruent f (Tile.pose ∘ B)) (hp : SquareGrid.Packing (Tile.pose ∘ B) 1 r)
    (hn : WithinChart t B) : CloseTo t r f := by
  let h := (B 6).y
  let M : Moves := fun i => delta (board t h i) (B i)
  have hw : Within M := by
    refine ⟨fun i => ⟨delta_unit (units hc h i) (hu i),(hn i).co⟩,
      fun i => (hn i).x,fun i => (hn i).y,fun i => (hn i).sn,?_,?_⟩
    · exact sub_self h
    · change 1*(B 6).v-0*(B 6).u = 0
      simp [hs]
  have heq : moved t h M = Tile.pose ∘ B := by
    funext i
    simp only [moved,M,delta_act (units hc h i),Function.comp_apply]
  have pack : SquareGrid.Packing (moved t h M) 1 r := heq.symm ▸ hp
  have hh := hw.force he (hcap.trans (by norm_num [SearchCap])) pack
  have lim := Affine.small_motion cert he hc hw hh pack hr hcap
  exact ⟨B,hcon,hp,ha,hs,local_stability_strong he hc hw hh pack hr lim⟩

theorem stability (h3 : ThreeBound) (h224 : Reject224) (h233 : Reduce233)
    (cert : Affine.All) (he : Enclosed t) (hc : Contacts t)
    (hr : t 25 ≤ r) (hcap : r ≤ SearchCap) (hp : SquareGrid.Packing f 1 r) :
    CloseTo t r f := by
  choose Q hQ using fun i => asPose_onto (f i) (hp.2.1 i)
  have e : asPose ∘ Q = f := funext hQ
  rw [←e] at hp ⊢
  have packed := ((asPose_packed Q r).mp hp).2
  have hs : r^2 ≤ SearchCap^2 := pow_le_pow_left₀ hp.1 hcap _
  obtain ⟨q,v,u,O,ho,h|h⟩ := core_source Seven.no_seven packed (hs.trans
    (by norm_num [SearchCap])) (h3 packed hs)
  · exact (h224 h hs).elim
  obtain ⟨b,hb⟩ := h233 h hs he hc
  have hu (i) : (realized b q v u O i).Unit := fromSeats_unit _ _
  have heq := recovered h ho b
  exact stable_chart cert he hc hu (by simp only [realized,slider_fixed])
    (by simp only [realized,slider_fixed]) hr hcap heq (heq.pull hu hp) hb

end
end ElevenPilot
