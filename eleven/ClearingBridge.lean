module
public import RimToLocal
public import ClearingZoom
public import ClearingEnd
public import ClearingInput
public import ClearingPrices
public import ElevenAssembly
@[expose] public section

/-! ## The remaining eight-site implication and its use for both orientations -/
namespace ElevenPilot.Clearing
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- The linear certificates only need to cover this implication. -/
def ToChart : Prop := ∀ {F : Fin 8 → Square}, Outside F → Prices F →
  (Close F → Low F (133/100)) → Simple F ∧ ShortInput F

theorem reduceFromCarrier
    (step : ∀ {F : Fin 8 → Square} {a : Square}, Outside F → Prices F → Carrier a F →
      Simple F ∧ ShortInput F) : Reduce233 := by
  intro q t u O s h hs x he _
  have cap : s ≤ R^2 := hs.trans (by norm_num [SearchCap,R])
  obtain ⟨b,c,g,p|p⟩ := restriction h cap
  · obtain ⟨f,z⟩ := @step (front t u O c) (jump (Pressure.face q b) 1) p
      (pricesFront h cap p) (carrierFront h g)
    exact ⟨false,chartFront h cap g f z he⟩
  · obtain ⟨f,z⟩ := @step (back q u O b) (Pressure.face (mirror t) c) p
      (pricesBack h cap p) (carrierBack h g)
    exact ⟨true,chartBack h cap g f z he⟩

theorem reduceFromChart (step : ToChart) : Reduce233 := by
  apply reduceFromCarrier
  intro F a p d c
  exact step p d (c.cheap p)

/-- The remaining global target has no reference to the algebraic root or
to the choice of orientation. All local quantifiers are discharged here. -/
theorem reduceFromZoom (h : Reduces foundation ClearingZoom0.start) : Reduce233 := by
  apply reduceFromChart
  intro F p d c
  have u := (h.trans ClearingZoom.sound) (F:=F) ⟨p,d,c⟩ p.location
  exact ⟨insideChart u,insideEnds u⟩

end
end ElevenPilot.Clearing
