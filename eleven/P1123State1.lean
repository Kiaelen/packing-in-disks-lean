module
public import ElevenBoard

@[expose] public section

namespace ElevenPilot.Path.C1123
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
def cv1_0 (i : ℕ) : ℕ :=
  let x : ℕ := 0x400080000000000000000000f960f4c0f4c100002c35027960800000000000000000000412840004000586a0b0d410000200000001000080000000000000000002094200020002c350586a0800010000000000000000000007cb07a607a608000161a813cb040000
  (x >>> (423*(i%16))) &&& 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def v1_0 : Domain := ⟨2,cv1_0⟩
def cv1_1 (i : ℕ) : ℕ :=
  let x : ℕ := 0x400080000000000000000000f960f4c0f4c100002c35027960800000000000000000000412840004000586a0b0d410000200000001000080000000000000000002094200020002c350586a0800010000000000000000000007cb07a607a608000161a813cb040000
  (x >>> (423*(i%16))) &&& 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def v1_1 : Domain := ⟨2,cv1_1⟩
def cv1_2 (i : ℕ) : ℕ :=
  let x : ℕ := 0x400080000000000000000000f960f4c0f4c100002c35027960800000000000000000000412840004000586a0b0d410000200000001000080000000000000000002094200020002c350586a0800010000000000000000000007cb07a607a608000161a813cb040000
  (x >>> (423*(i%16))) &&& 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def v1_2 : Domain := ⟨2,cv1_2⟩
def cv1_3 (i : ℕ) : ℕ :=
  let x : ℕ := 0x400080000000000000000000f960f4c0f4c100002c35027960800000000000000000000412840004000586a0b0d410000200000001000080000000000000000002094200020002c350586a0800010000000000000000000007cb07a607a608000161a813cb040000
  (x >>> (423*(i%16))) &&& 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def v1_3 : Domain := ⟨2,cv1_3⟩
def m1_01 (i : ℕ) : Row := if i < 1 then (⟨0x743207913,0x0⟩) else (⟨0x7a0a07fff,0x0⟩)
def m1_02 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x66e00614e⟩) else (⟨0x8003,0x614c05bb1⟩)
def m1_03 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x5c98056ef⟩) else (⟨0x0,0x56f605148⟩)
def m1_10 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x7fff07913⟩) else (⟨0x0,0x7a0a07432⟩)
def m1_12 (i : ℕ) : Row := if i < 1 then (⟨0x746b07a1b,0x0⟩) else (⟨0x79a107db0,0x0⟩)
def m1_13 (i : ℕ) : Row := if i < 1 then (⟨0x83ef,0x5f02053f3⟩) else (⟨0x0,0x53f3⟩)
def m1_20 (i : ℕ) : Row := if i < 1 then (⟨0x5bb10614e,0x800300000⟩) else (⟨0x614c066e0,0x0⟩)
def m1_21 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x7db007a1b⟩) else (⟨0x0,0x79a10746b⟩)
def m1_23 (i : ℕ) : Row := if i < 1 then (⟨0x792607c02,0x0⟩) else (⟨0x7ce0083bf,0x0⟩)
def m1_30 (i : ℕ) : Row := if i < 1 then (⟨0x5148056ef,0x0⟩) else (⟨0x56f605c98,0x0⟩)
def m1_31 (i : ℕ) : Row := if i < 1 then (⟨0x53f3053f3,0x83ef⟩) else (⟨0x5f02,0x0⟩)
def m1_32 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x83bf07c02⟩) else (⟨0x0,0x7ce007926⟩)
def board1 : Board := ⟨v1_0,v1_1,v1_2,v1_3,m1_01,m1_02,m1_03,m1_10,m1_12,m1_13,m1_20,m1_21,m1_23,m1_30,m1_31,m1_32⟩
end

end ElevenPilot.Path.C1123
