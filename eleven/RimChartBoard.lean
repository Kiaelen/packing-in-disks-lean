module
public import RimChartTable
@[expose] public section

/-! ## Read the exact center and unturned axis values in long-band order -/
namespace ElevenPilot.Clearing
open Real Twelve ElevenRoot Quadratic
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def canonical (t : Vec 26) : Fin 8 → Tile :=
  ![⟨t 2,t 3,1,0⟩,
    ⟨t 0,t 1,1,0⟩,
    ⟨t 4,t 5,1,0⟩,
    ⟨t 8,t 9,-t 24,t 23⟩,
    ⟨t 19,t 20,-t 21,-t 22⟩,
    ⟨t 6,t 7,-t 21,-t 22⟩,
    ⟨t 17,t 18,-1,0⟩,
    ⟨t 13,t 14,-t 24,t 23⟩]

structure Centered (b : Tile) (p : Sample) : Prop where
  x : |b.x-val p.X| ≤ 1/1000000
  y : |b.y-val p.Y| ≤ 1/1000000
  c : |b.u-val p.c| ≤ 1/1000000
  s : |b.v-val p.s| ≤ 1/1000000

variable {t : Vec 26}

theorem fromSeed (h : Enclosed t) (i : Fin 26) (x : ℤ)
    (d : |1000000*seed i-x*ElevenRoot.scale| ≤ ElevenRoot.scale-1000000) :
    |t i-val x| ≤ 1/1000000 := by
  have k : |1000000*(seed i:ℝ)-x*ElevenRoot.scale| ≤ (ElevenRoot.scale:ℝ)-1000000 := by exact_mod_cast d
  have e := h i
  rw [abs_le] at e k
  unfold val
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ scale_pos <;> linarith only [k,e]

private theorem negSeed (h : Enclosed t) (i : Fin 26) (x : ℤ)
    (d : |1000000*seed i-(-x)*ElevenRoot.scale| ≤ ElevenRoot.scale-1000000) :
    |-t i-val x| ≤ 1/1000000 := by
  rw [←abs_neg,show -(-t i-val x)=t i-val (-x) by simp [val];ring]
  exact fromSeed h i (-x) d

theorem centered (h : Enclosed t) (i : Fin 8) :
    Centered (canonical t i) (model i) := by
  fin_cases i <;> constructor <;> simp only [model,canonical]
  all_goals first
    | apply fromSeed h; decide +kernel
    | apply negSeed h; decide +kernel
    | norm_num [val]

end
end ElevenPilot.Clearing
