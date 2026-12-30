module
public import ClearingStock
public import ClearingHighRows
public import ClearingRouteBase
@[expose] public section
set_option Elab.async false

/-! ## Contributions from the high end of the final outer side

The two extra rows may only be used when the whole ambient panel
satisfies their respective upper bounds on the axial coordinate. -/
namespace ElevenPilot.Clearing.Arm
open Twelve Short
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def limitX (u : ℤ) : Domain := fun i =>
  if i=6 then {foundation 6 with X := u} else foundation i

def rateCode : Code := [⟨limitX 1435000,rate14Row⟩,⟨limitX 1480000,rate16Row⟩]

theorem rateLicensed : Licensed rateCode := by
  refine Licensed.cons ?_ (Licensed.cons ?_ Licensed.base)
  · intro F h p
    obtain ⟨q,c⟩ := h.carrier
    exact rate14_holds (c.rate14 h.outer) (B:=limitX 1435000) p (by decide +kernel)
  · intro F h p
    obtain ⟨q,c⟩ := h.carrier
    exact rate16_holds (c.rate16 h.outer) (B:=limitX 1480000) p (by decide +kernel)

variable {F : Sites} {P : Atlas} {B : Domain} {p q : Stop}

def closeHigh (P : Atlas) (p q : Stop) (r : Return) :=
  let M := update P p q
  let S : Stock := ⟨M,r.prices,[]⟩
  r.rows.all (fun k => S.admitted rateCode (k &&& 65535)) &&
  decide (((S.combine rateCode r.rows).plus
    ((line 6 0 p q).times (-100000000))).maxAt M ≤ 0)

variable {F : Sites} {P : Atlas} {B : Domain} {p q : Stop}

theorem closeHigh_ok {r : Return} (h : Source F) (c : Covered P F)
    (hp : p.panel.Covers (F 6) (origin F)) (hq : q.panel.Covers (F 0) (origin F))
    (ok : closeHigh P p q r=true) : p.val (F 6) ≤ q.val (F 0) := by
  have g : Covered (update P p q) F := by
    intro i
    unfold update
    split
    · subst i; exact hp
    split
    · subst i; exact hq
    exact c i
  simp only [closeHigh,Bool.and_eq_true,decide_eq_true_eq] at ok
  let S : Stock := ⟨update P p q,r.prices,[]⟩
  have b := Stock.combine_sound (S:=S) (l:=r.rows) h g (by rfl) rateLicensed ok.1
  exact line_holds.mp (b.reduce g
    (by decide : 0 < (100000000:ℕ)) ok.2)

def rightHigh (P : Atlas) (B : Domain) (r : Road) (L : List Return) :=
  r.opened B 4 5 6 0 38336 && across (fun a => closeHigh P a r.last) r.two L

theorem rightHigh_ok (h : Source F) (c : Covered P F) (b : Located B F)
    {r : Road} {L : List Return}
    (ok : rightHigh P B r L=true) : (line 4 0 r.first r.last).Holds F := by
  rw [rightHigh,Bool.and_eq_true] at ok
  obtain ⟨q,hq,c₂,c₃,s⟩ := Road.proceed h.outer b h.outer.o56 h.outer.o67 ok.1
  obtain ⟨v,hv⟩ := across_ok hq ok.2
  exact line_holds.mpr (s.trans (closeHigh_ok h c c₂ c₃ hv))

end
end ElevenPilot.Clearing.Arm
