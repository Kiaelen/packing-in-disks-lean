module
public import TurnChart
public import TurnTiles
@[expose] public section

namespace ElevenPilot.Front233
open Mesh
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

def cover : Tree := (.splitY 25000 (.splitX 50000 (.splitY 10000 (.splitX 40000 (.splitY 5000 (.splitX 35000 (.tile 0) (.tile 2)) (.splitX 35000 (.tile 4) (.tile 6))) (.splitY 5000 (.splitX 45000 (.tile 8) (.tile 10)) (.splitX 45000 (.tile 12) (.tile 14)))) (.splitX 40000 (.splitY 15000 (.splitX 35000 (.tile 16) (.tile 18)) (.splitY 20000 (.splitX 35000 (.tile 20) (.tile 22)) (.splitX 35000 (.tile 24) (.tile 26)))) (.splitY 15000 (.splitX 45000 (.tile 28) (.tile 30)) (.splitY 20000 (.splitX 45000 (.tile 32) (.tile 34)) (.splitX 45000 (.tile 36) (.tile 38)))))) (.splitY 10000 (.splitX 60000 (.splitY 5000 (.splitX 55000 (.tile 40) (.tile 42)) (.splitX 55000 (.tile 44) (.tile 46))) (.splitY 5000 (.splitX 65000 (.tile 48) (.tile 50)) (.splitX 65000 (.tile 52) (.tile 54)))) (.splitX 60000 (.splitY 15000 (.splitX 55000 (.tile 56) (.tile 58)) (.splitY 20000 (.splitX 55000 (.tile 60) (.tile 62)) (.splitX 55000 (.tile 64) (.tile 66)))) (.splitY 15000 (.splitX 65000 (.tile 68) (.tile 70)) (.splitY 20000 (.splitX 65000 (.tile 72) (.tile 74)) (.splitX 65000 (.tile 76) (.tile 78))))))) (.splitX 50000 (.splitY 35000 (.splitX 40000 (.splitY 30000 (.splitX 35000 (.tile 80) (.tile 82)) (.splitX 35000 (.tile 84) (.tile 86))) (.splitY 30000 (.splitX 45000 (.tile 88) (.tile 90)) (.splitX 45000 (.tile 92) (.tile 94)))) (.splitY 40000 (.splitX 40000 (.tile 96) (.splitX 45000 (.tile 98) (.tile 100))) (.splitY 45000 (.splitX 45000 (.tile 102) (.tile 104)) (.tile 106)))) (.splitY 40000 (.splitX 60000 (.splitY 30000 (.splitX 55000 (.tile 108) (.tile 110)) (.splitY 35000 (.splitX 55000 (.tile 112) (.tile 114)) (.splitX 55000 (.tile 116) (.tile 118)))) (.splitY 30000 (.splitX 65000 (.tile 120) (.tile 122)) (.splitY 35000 (.splitX 65000 (.tile 124) (.tile 126)) (.splitX 65000 (.tile 128) (.tile 130))))) (.splitX 60000 (.splitY 45000 (.splitX 55000 (.tile 132) (.tile 134)) (.splitY 50000 (.splitX 55000 (.tile 136) (.tile 138)) (.splitX 55000 (.tile 140) (.tile 142)))) (.splitY 45000 (.splitX 65000 (.tile 144) (.tile 146)) (.tile 148))))))

theorem cover_ok : verify sheet cover initial = true := by decide +kernel

def Good (i : ℕ) : Prop :=
  sheet.verifyLabel P256.table P256.rebate P256.angles i = true ∧
  sheet.verifyRow P256.table i = true

def ValidPrefix (n : ℕ) : Prop := ∀ i, i < n → Good i

theorem start : ValidPrefix 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem extend (n : ℕ) (good : Good n) (h : ValidPrefix n) : ValidPrefix (n+1) := by
  intro i hi
  rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with e|e
  · rwa [e]
  · exact h i e

end ElevenPilot.Front233
