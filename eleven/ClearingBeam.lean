module
public import ClearingHighArm
@[expose] public section

/-! Closing the right path using the short path constraint on high panels. -/
namespace ElevenPilot.Clearing.Arm
open Twelve Short
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def beamBox : Domain := fun i =>
  if i=6 then {foundation 6 with y := 560000}
  else if i=0 then {foundation 0 with y := -490000}
  else foundation i

def beamCode : Code := rateCode ++ [⟨beamBox,focusRow⟩]

theorem beamLicensed : Licensed beamCode := by
  intro v hv
  rcases List.mem_append.mp hv with x|x
  · exact rateLicensed v x
  obtain rfl := List.mem_singleton.mp x
  intro F h p
  exact focus_holds h.focused (B:=beamBox) p (by decide +kernel)

variable {F : Sites} {P : Atlas} {B : Domain} {p q : Stop}

def closeBeam (P : Atlas) (p q : Stop) (r : Return) :=
  let M := update P p q
  let S : Stock := ⟨M,r.prices,[]⟩
  r.rows.all (fun k => S.admitted beamCode (k &&& 65535)) &&
  decide (((S.combine beamCode r.rows).plus
    ((line 6 0 p q).times (-100000000))).maxAt M ≤ 0)

variable {F : Sites} {P : Atlas} {B : Domain} {p q : Stop}

theorem closeBeam_ok {r : Return} (h : Source F) (c : Covered P F)
    (hp : p.panel.Covers (F 6) (origin F)) (hq : q.panel.Covers (F 0) (origin F))
    (ok : closeBeam P p q r=true) : p.val (F 6) ≤ q.val (F 0) := by
  have g : Covered (update P p q) F := by
    intro i
    unfold update
    split
    · subst i; exact hp
    split
    · subst i; exact hq
    exact c i
  simp only [closeBeam,Bool.and_eq_true,decide_eq_true_eq] at ok
  let S : Stock := ⟨update P p q,r.prices,[]⟩
  have b := Stock.combine_sound (S:=S) (l:=r.rows) h g (by rfl) beamLicensed ok.1
  exact line_holds.mp (b.reduce g
    (by decide : 0 < (100000000:ℕ)) ok.2)

def rightBeam (P : Atlas) (B : Domain) (r : Road) (L : List Return) :=
  r.opened B 4 5 6 0 38336 && across (fun a => closeBeam P a r.last) r.two L

theorem rightBeam_ok (h : Source F) (c : Covered P F) (b : Located B F)
    {r : Road} {L : List Return}
    (ok : rightBeam P B r L=true) : (line 4 0 r.first r.last).Holds F := by
  rw [rightBeam,Bool.and_eq_true] at ok
  obtain ⟨q,hq,c₂,c₃,s⟩ := Road.proceed h.outer b h.outer.o56 h.outer.o67 ok.1
  obtain ⟨v,hv⟩ := across_ok hq ok.2
  exact line_holds.mpr (s.trans (closeBeam_ok h c c₂ c₃ hv))

end
end ElevenPilot.Clearing.Arm
