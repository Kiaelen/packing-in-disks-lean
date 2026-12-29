module
public import ElevenLink
public import ElevenSeven
@[expose] public section

/-! ## Logical assembly of the global proof from three independent bounds -/
namespace ElevenPilot
open Twelve Quadratic ElevenRoot SquareGrid Real
noncomputable section
set_option maxHeartbeats 2000000

def SearchCap : ℝ := 2.21386685

def ThreeBound : Prop :=
  ∀ {Q : Fin 11 → Square} {s : ℝ}, Twelve.Packing Q s → s ≤ SearchCap^2 → countIn Q = 3

def Reject224 : Prop :=
  ∀ {q t u : Square} {O : Fin 8 → Square} {s : ℝ},
    ThreeCore q t u O s 2 2 4 → s ≤ SearchCap^2 → False

def Reduce233 : Prop :=
  ∀ {q t u : Square} {O : Fin 8 → Square} {s : ℝ},
    ThreeCore q t u O s 2 3 3 → s ≤ SearchCap^2 →
    ∀ {x : Vec 26}, Enclosed x → Contacts x → ∃ b, WithinChart x (realized b q t u O)

variable {x : Vec 26}

theorem from_global (h3 : ThreeBound) (h224 : Reject224) (h233 : Reduce233)
    (he : Enclosed x) (hc : Contacts x)
    {f : Fin 11 → Pose} {r : ℝ} (hr : r ≤ x 25)
    (hp : SquareGrid.Packing f 1 r) :
    r = x 25 ∧ InFamily x f := by
  choose Q hQ using fun i => asPose_onto (f i) (hp.2.1 i)
  have e : asPose ∘ Q = f := funext hQ
  rw [←e] at hp ⊢
  have packed := ((asPose_packed Q r).mp hp).2
  have hs : r^2 ≤ SearchCap^2 :=
    pow_le_pow_left₀ hp.1 (by unfold SearchCap; linarith only [hr,(radius_bounds he).2]) _
  obtain ⟨q,t,u,O,ho,h|h⟩ := core_source Seven.no_seven packed (hs.trans
    (by norm_num [SearchCap])) (h3 packed hs)
  · exact (h224 h hs).elim
  · obtain ⟨b,hb⟩ := h233 h hs he hc
    exact from_chart he hc packed hp.1 hr h ho b hb

theorem complete_min (h3 : ThreeBound) (h224 : Reject224) (h233 : Reduce233)
    (he : Enclosed x) (hc : Contacts x) :
    IsLeast {r : ℝ | UnitFeasible 11 r} (x 25) := by
  refine ⟨⟨_,family he hc (h:=ElevenRoot.bottom x) ⟨le_rfl,(moving_nontrivial he).le⟩⟩,?_⟩
  rintro r ⟨f,hf⟩
  exact le_of_not_gt fun h => h.ne (from_global h3 h224 h233 he hc h.le hf).1

theorem complete_class (h3 : ThreeBound) (h224 : Reject224) (h233 : Reduce233)
    (he : Enclosed x) (hc : Contacts x) (f : Fin 11 → Pose) :
    SquareGrid.Packing f 1 (x 25) ↔ InFamily x f := by
  refine ⟨fun h => (from_global h3 h224 h233 he hc le_rfl h).2,?_⟩
  rintro ⟨hv,h,hl,hu,heq⟩
  exact heq.pack hv (family he hc ⟨hl,hu⟩)

end
end ElevenPilot
