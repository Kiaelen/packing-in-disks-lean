module
public import ElevenBoard

@[expose] public section

namespace ElevenPilot.Path.C1222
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
def m1_01 (i : ℕ) : Row := if i < 1 then (⟨0x74b107982,0x0⟩) else (⟨0x798207dfd,0x0⟩)
def m1_02 (i : ℕ) : Row := if i < 1 then (⟨0x8003,0x6106058a1⟩) else (⟨0x8962,0x5b8905655⟩)
def m1_03 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x57a0051a4⟩) else (⟨0x0,0x520004c66⟩)
def m1_10 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x7dfd07982⟩) else (⟨0x0,0x7982074b1⟩)
def m1_12 (i : ℕ) : Row := if i < 1 then (⟨0x792b07efe,0x0⟩) else (⟨0x7f0608422,0x0⟩)
def m1_13 (i : ℕ) : Row := if i < 1 then (⟨0x8248088d8,0x5c2a00000⟩) else (⟨0x8dba,0x56b600000⟩)
def m1_20 (i : ℕ) : Row := if i < 1 then (⟨0x5655058a1,0x896208003⟩) else (⟨0x5b8906106,0x0⟩)
def m1_21 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x842207efe⟩) else (⟨0x0,0x7f060792b⟩)
def m1_23 (i : ℕ) : Row := if i < 1 then (⟨0x795707bc2,0x0⟩) else (⟨0x7ed2084a0,0x0⟩)
def m1_30 (i : ℕ) : Row := if i < 1 then (⟨0x4c66051a4,0x0⟩) else (⟨0x5200057a0,0x0⟩)
def m1_31 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x8dba088d8⟩) else (⟨0x56b605c2a,0x8248⟩)
def m1_32 (i : ℕ) : Row := if i < 1 then (⟨0x0,0x84a007bc2⟩) else (⟨0x0,0x7ed207957⟩)
def board1 : Board := ⟨v1_0,v1_1,v1_2,v1_3,m1_01,m1_02,m1_03,m1_10,m1_12,m1_13,m1_20,m1_21,m1_23,m1_30,m1_31,m1_32⟩
end

end ElevenPilot.Path.C1222
