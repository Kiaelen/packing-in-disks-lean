module
public import ClearingArms
@[expose] public section

/-! ## The last transition can use a convex combination of established endpoint prices. -/
namespace ElevenPilot.Clearing.Arm
open Twelve Short
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

structure Return where
  prices : Discounts
  rows : List ℕ

def update (P : Atlas) (p q : Stop) : Atlas :=
  fun i => if i=6 then p.panel else if i=0 then q.panel else P i

def close (P : Atlas) (p q : Stop) (r : Return) :=
  let M := update P p q
  r.rows.all (fun k => globalCheck r.prices (domainOf M) (k &&& 31)) &&
  decide (((variableSum r.prices r.rows).plus
    ((line 6 0 p q).times (-100000000))).maxAt M ≤ 0)

variable {F : Sites} {P : Atlas} {B : Domain} {p q : Stop}

theorem close_ok {r : Return} (h : Input F) (c : Covered P F)
    (hp : p.panel.Covers (F 6) (origin F)) (hq : q.panel.Covers (F 0) (origin F))
    (ok : close P p q r=true) : p.val (F 6) ≤ q.val (F 0) := by
  have g : Covered (update P p q) F := by
    intro i
    unfold update
    split
    · subst i; exact hp
    split
    · subst i; exact hq
    exact c i
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at ok
  have v : Located (domainOf (update P p q)) F := fun i => (g i).bounds
  exact line_holds.mp ((variableSum_sound h v r.prices r.rows ok.1).reduce g
    (by decide : 0 < (100000000:ℕ)) ok.2)

def right (P : Atlas) (B : Domain) (r : Road) (L : List Return) :=
  r.opened B 4 5 6 0 38336 && across (fun a => close P a r.last) r.two L

theorem right_ok (h : Input F) (c : Covered P F) (b : Located B F)
    {r : Road} {L : List Return}
    (ok : right P B r L=true) : (line 4 0 r.first r.last).Holds F := by
  rw [right,Bool.and_eq_true] at ok
  obtain ⟨q,hq,c₂,c₃,s⟩ := Road.proceed h.outer b h.outer.o56 h.outer.o67 ok.1
  obtain ⟨v,hv⟩ := across_ok hq ok.2
  exact line_holds.mpr (s.trans (close_ok h c c₂ c₃ hv))

end
end ElevenPilot.Clearing.Arm
