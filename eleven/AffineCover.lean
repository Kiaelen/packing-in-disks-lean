module
public import SignedRange
public import SliceReflect
public import AffinePair0
public import AffinePair1
public import AffinePair2
public import AffinePair3
public import AffinePair4
public import AffinePair5
public import AffinePair6
public import AffinePair7
public import AffinePair8
public import AffinePair9
public import AffinePair10
public import AffinePair11
public import AffinePair12
public import AffinePair13
public import AffinePair14
public import AffinePair15

@[expose] public section
namespace LocalEleven.Affine
open Quadratic Multiplier
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem original : D.Reflects W := ⟨matchA,matchQ,matchF⟩

theorem mounted {b : Table 33 31} {s : ℤ} {i : Fin 31}
    (ha : b.a = W.a) (hq : b.q = W.q)
    (h : D.check b tariff i s = true) : Witness i s := by
  have hr : D.Reflects b := by
    refine ⟨?_,?_,?_⟩
    · rw [ha]
      exact original.equalA
    · rw [hq]
      exact original.equalQ
    · rw [hq]
      exact original.equalF
  exact ⟨b,ha,hq,D.reflect b hr h⟩

theorem signs : All := by
  intro j
  fin_cases j
  · exact ⟨mounted (b:=b0) rfl rfl check0,
      mounted (b:=b1) rfl rfl check1⟩
  · exact ⟨mounted (b:=b2) rfl rfl check2,
      mounted (b:=b3) rfl rfl check3⟩
  · exact ⟨mounted (b:=b4) rfl rfl check4,
      mounted (b:=b5) rfl rfl check5⟩
  · exact ⟨mounted (b:=b6) rfl rfl check6,
      mounted (b:=b7) rfl rfl check7⟩
  · exact ⟨mounted (b:=b8) rfl rfl check8,
      mounted (b:=b9) rfl rfl check9⟩
  · exact ⟨mounted (b:=b10) rfl rfl check10,
      mounted (b:=b11) rfl rfl check11⟩
  · exact ⟨mounted (b:=b12) rfl rfl check12,
      mounted (b:=b13) rfl rfl check13⟩
  · exact ⟨mounted (b:=b14) rfl rfl check14,
      mounted (b:=b15) rfl rfl check15⟩
  · exact ⟨mounted (b:=b16) rfl rfl check16,
      mounted (b:=b17) rfl rfl check17⟩
  · exact ⟨mounted (b:=b18) rfl rfl check18,
      mounted (b:=b19) rfl rfl check19⟩
  · exact ⟨mounted (b:=b20) rfl rfl check20,
      mounted (b:=b21) rfl rfl check21⟩
  · exact ⟨mounted (b:=b22) rfl rfl check22,
      mounted (b:=b23) rfl rfl check23⟩
  · exact ⟨mounted (b:=b24) rfl rfl check24,
      mounted (b:=b25) rfl rfl check25⟩
  · exact ⟨mounted (b:=b26) rfl rfl check26,
      mounted (b:=b27) rfl rfl check27⟩
  · exact ⟨mounted (b:=b28) rfl rfl check28,
      mounted (b:=b29) rfl rfl check29⟩
  · exact ⟨mounted (b:=b30) rfl rfl check30,
      mounted (b:=b31) rfl rfl check31⟩
  · exact ⟨mounted (b:=b32) rfl rfl check32,
      mounted (b:=b33) rfl rfl check33⟩
  · exact ⟨mounted (b:=b34) rfl rfl check34,
      mounted (b:=b35) rfl rfl check35⟩
  · exact ⟨mounted (b:=b36) rfl rfl check36,
      mounted (b:=b37) rfl rfl check37⟩
  · exact ⟨mounted (b:=b38) rfl rfl check38,
      mounted (b:=b39) rfl rfl check39⟩
  · exact ⟨mounted (b:=b40) rfl rfl check40,
      mounted (b:=b41) rfl rfl check41⟩
  · exact ⟨mounted (b:=b42) rfl rfl check42,
      mounted (b:=b43) rfl rfl check43⟩
  · exact ⟨mounted (b:=b44) rfl rfl check44,
      mounted (b:=b45) rfl rfl check45⟩
  · exact ⟨mounted (b:=b46) rfl rfl check46,
      mounted (b:=b47) rfl rfl check47⟩
  · exact ⟨mounted (b:=b48) rfl rfl check48,
      mounted (b:=b49) rfl rfl check49⟩
  · exact ⟨mounted (b:=b50) rfl rfl check50,
      mounted (b:=b51) rfl rfl check51⟩
  · exact ⟨mounted (b:=b52) rfl rfl check52,
      mounted (b:=b53) rfl rfl check53⟩
  · exact ⟨mounted (b:=b54) rfl rfl check54,
      mounted (b:=b55) rfl rfl check55⟩
  · exact ⟨mounted (b:=b56) rfl rfl check56,
      mounted (b:=b57) rfl rfl check57⟩
  · exact ⟨mounted (b:=b58) rfl rfl check58,
      mounted (b:=b59) rfl rfl check59⟩
  · exact ⟨mounted (b:=b60) rfl rfl check60,
      mounted (b:=b61) rfl rfl check61⟩

end LocalEleven.Affine
