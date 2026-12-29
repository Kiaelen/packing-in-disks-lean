module
public import RimChartAxis
public import RimChartSmall
@[expose] public section

/-! ## Assemble all eleven local checks in the order of the contact equations -/
namespace ElevenPilot.Clearing.Chart
open Real Twelve ElevenRoot Quadratic Pressure
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Seats (S : Fin 11 → Square) (F : Fin 8 → Square) (d : ℝ) : Prop where
  clock : ∀ q, anchorTile q ((F 6).θ+d-π)=anchorTile q ((S 6).θ-π)
  first : ∀ a, anchorTile (F 0) a=orient (anchorTile (S 1) a) 1
  o₂ : F 1=S 0
  o₃ : F 2=S 2
  o₄ : F 3=S 4
  o₅ : F 4=S 10
  o₆ : F 5=S 3
  o₇ : F 6=S 9
  third : F 7=S 7

variable {t : Vec 26} {S : Fin 11 → Square} {F : Fin 8 → Square} {d : ℝ}

theorem within (h : Enclosed t) (r : Seats S F d) (b : Simple F)
    (hd : |d-leading (F 6)| ≤ 43/10000)
    (hx : |(S 6).a-52377/100000| ≤ 5/1000)
    (h₀ : Short.Relaxed.Near Short.Plus.bStar (S 5) (S 6).θ)
    (h₁ : Short.Relaxed.Near Short.Plus.cStar (S 8) (S 6).θ) :
    WithinChart t (fromSeats S) := by
  have z (i : Fin 8) : Near (canonical t i) (anchorTile (F i) ((S 6).θ-π)) := by
    rw [←r.clock]
    exact enterAll h b hd i
  intro i
  fin_cases i
  · have k := z 1
    rw [r.o₂] at k
    exact k
  · have k := z 0
    rw [r.first] at k
    exact k
  · have k := z 2
    rw [r.o₃] at k
    exact k
  · have k := quarter (z 5) 2
    rw [r.o₆] at k
    change Near (orient ⟨t 6,t 7,-t 21,-t 22⟩ 2) _ at k
    simp only [orient,neg_neg] at k
    exact k
  · have k := quarter (z 3) 3
    rw [r.o₄] at k
    change Near (orient ⟨t 8,t 9,-t 24,t 23⟩ 3) _ at k
    rw [show orient ⟨t 8,t 9,-t 24,t 23⟩ 3=⟨t 8,t 9,t 23,t 24⟩ by simp [orient]] at k
    exact k
  · exact short₀ h h₀ _
  · exact slide h hx
  · have k := quarter (z 7) 3
    rw [r.third] at k
    change Near (orient ⟨t 13,t 14,-t 24,t 23⟩ 3) _ at k
    rw [show orient ⟨t 13,t 14,-t 24,t 23⟩ 3=⟨t 13,t 14,t 23,t 24⟩ by simp [orient]] at k
    exact k
  · exact short₁ h h₁ _
  · have k := quarter (z 6) 2
    rw [r.o₇] at k
    change Near (orient ⟨t 17,t 18,-1,0⟩ 2) _ at k
    simp only [orient,neg_neg,neg_zero] at k
    exact k
  · have k := quarter (z 4) 2
    rw [r.o₅] at k
    change Near (orient ⟨t 19,t 20,-t 21,-t 22⟩ 2) _ at k
    simp only [orient,neg_neg] at k
    exact k

end
end ElevenPilot.Clearing.Chart
