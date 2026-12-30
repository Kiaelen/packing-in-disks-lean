module
public import ClearingAnnulus
public import ClearingLowerBand
public import ClearingBridge
public import ClearingGuard
public import ClearingLanes
@[expose] public section
set_option Elab.async false

/-! Joining both height ranges and the final contraction. -/
namespace ElevenPilot.Clearing
open Real Twelve StarterPanel
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem fromBands : Shrinks ClearingLanes.zone ClearingZoom0.start := by
  apply Shrinks.cut 6 1 290000
  · exact (Shrinks.basic (B:=ClearingLowerBand0.start) (by decide +kernel)).trans
      ClearingLowerBand.sound
  exact ((Shrinks.basic (B:=ClearingInner0.start) (by decide +kernel)).trans
    ClearingAnnulus.sound).trans (Shrinks.basic (by decide +kernel))

theorem reduceFromSource
    (step : ∀ {F : Fin 8 → Square} {a : Square}, Outside F → Prices F → Carrier a F → Focused F →
      Simple F ∧ ShortInput F) : Reduce233 := by
  intro q t u O s h hs x he _
  have cap : s ≤ R^2 := hs.trans (by norm_num [SearchCap,R])
  obtain ⟨b,c,g,p|p⟩ := restriction h cap
  · obtain ⟨f,z⟩ := @step (front t u O c) (jump (Pressure.face q b) 1) p
      (pricesFront h cap p) (carrierFront h g) (focusFront h cap p)
    exact ⟨false,chartFront h cap g f z he⟩
  · obtain ⟨f,z⟩ := @step (back q u O b) (Pressure.face (mirror t) c) p
      (pricesBack h cap p) (carrierBack h g) (focusBack h cap p)
    exact ⟨true,chartBack h cap g f z he⟩

theorem reduce_bands (core : Shrinks guarded ClearingLanes.central)
    (lane : Shrinks ClearingLanes.central ClearingLanes.zone) : Reduce233 := by
  apply reduceFromSource
  intro F a p d c f
  have h : Source F := ⟨⟨p,d,c.cheap p⟩,c.stretch p,⟨a,c⟩,f⟩
  have u := (((core.trans lane).trans fromBands).trans ClearingZoom.sound.strengthen) h p.guarded
  exact ⟨insideChart u,insideEnds u⟩

end
end ElevenPilot.Clearing
