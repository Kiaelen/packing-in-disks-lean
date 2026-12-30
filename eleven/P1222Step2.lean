module
public import P1222State1
public import P1222State2
public import X1222Tiles

@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
def p2_0 (i : ℕ) : ℕ :=
  let x : ℕ := 0x6000000000000000000000a61a800000000000000000000002000000000000000000000261a80
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a2_0 : advance v1_0 v2_0 m1_01 m1_02 m1_03 v1_1.size v1_2.size v1_3.size p2_0=true := by decide +kernel
def p2_1 (i : ℕ) : ℕ :=
  let x : ℕ := 0x6000000000000000000000a61a800000000000000000000002000000000000000000000261a80
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a2_1 : advance v1_1 v2_1 m1_10 m1_12 m1_13 v1_0.size v1_2.size v1_3.size p2_1=true := by decide +kernel
def p2_2 (i : ℕ) : ℕ :=
  let x : ℕ := 0x6000000000000000000000a61a800000000000000000000002000000000000000000000261a80
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a2_2 : advance v1_2 v2_2 m1_20 m1_21 m1_23 v1_0.size v1_1.size v1_3.size p2_2=true := by decide +kernel
def p2_3 (i : ℕ) : ℕ :=
  let x : ℕ := 0x6000000000000000000000a61a800000000000000000000002000000000000000000000261a80
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a2_3 : advance v1_3 v2_3 m1_30 m1_31 m1_32 v1_0.size v1_1.size v1_2.size p2_3=true := by decide +kernel
theorem d2_01a0 : PairSpan v2_0 v2_1 m1_01 m2_01 m2_10 1 0 4 := verifyPairs (by decide +kernel)
theorem d2_02a0 : PairSpan v2_0 v2_2 m1_02 m2_02 m2_20 3 0 4 := verifyPairs (by decide +kernel)
theorem d2_03a0 : PairSpan v2_0 v2_3 m1_03 m2_03 m2_30 5 0 4 := verifyPairs (by decide +kernel)
theorem d2_12a0 : PairSpan v2_1 v2_2 m1_12 m2_12 m2_21 2 0 4 := verifyPairs (by decide +kernel)
theorem d2_13a0 : PairSpan v2_1 v2_3 m1_13 m2_13 m2_31 4 0 4 := verifyPairs (by decide +kernel)
theorem d2_23a0 : PairSpan v2_2 v2_3 m1_23 m2_23 m2_32 2 0 4 := verifyPairs (by decide +kernel)
theorem stage2 {q t u v : Square} (h : FourCycleAll q t u v 1 2 2 2) (keys : ArgSpan args 0 argCount) (old : Present q t u v board1) : Present q t u v board2 := by
  obtain ⟨i,j,k,l,st⟩ := old
  have kn0 := known_of (P:=v2_0) keys (by decide +kernel)
  obtain ⟨i0,h0,pr0⟩ := advance_sound kn0 a2_0 st.a st.b.index st.c.index st.d.index st.ab st.ac st.ad
  have kn1 := known_of (P:=v2_1) keys (by decide +kernel)
  obtain ⟨i1,h1,pr1⟩ := advance_sound kn1 a2_1 st.b st.a.index st.c.index st.d.index st.ba st.bc st.bd
  have kn2 := known_of (P:=v2_2) keys (by decide +kernel)
  obtain ⟨i2,h2,pr2⟩ := advance_sound kn2 a2_2 st.c st.a.index st.b.index st.d.index st.ca st.cb st.cd
  have kn3 := known_of (P:=v2_3) keys (by decide +kernel)
  obtain ⟨i3,h3,pr3⟩ := advance_sound kn3 a2_3 st.d st.a.index st.b.index st.c.index st.da st.db st.dc
  have g01 : Both q t 1 := ⟨by decide,by decide,h.plus.adjacent.1,h.tq⟩
  have g02 : Both q u 3 := ⟨by decide,by decide,h.plus.qu,h.plus.uq⟩
  have g03 : Both q v 5 := ⟨by decide,by decide,h.qv,h.plus.adjacent.2.2.2⟩
  have g12 : Both t u 2 := ⟨by decide,by decide,h.plus.adjacent.2.1,h.ut⟩
  have g13 : Both t v 4 := ⟨by decide,by decide,h.plus.tv,h.plus.vt⟩
  have g23 : Both u v 2 := ⟨by decide,by decide,h.plus.adjacent.2.2.1,h.vu⟩
  obtain ⟨r01,r10⟩ := usePairs d2_01a0 g01 h0 h1 pr0 pr1 st.ab
  obtain ⟨r02,r20⟩ := usePairs d2_02a0 g02 h0 h2 pr0 pr2 st.ac
  obtain ⟨r03,r30⟩ := usePairs d2_03a0 g03 h0 h3 pr0 pr3 st.ad
  obtain ⟨r12,r21⟩ := usePairs d2_12a0 g12 h1 h2 pr1 pr2 st.bc
  obtain ⟨r13,r31⟩ := usePairs d2_13a0 g13 h1 h3 pr1 pr3 st.bd
  obtain ⟨r23,r32⟩ := usePairs d2_23a0 g23 h2 h3 pr2 pr3 st.cd
  exact ⟨i0,i1,i2,i3,h0,h1,h2,h3,r01,r02,r03,r10,r12,r13,r20,r21,r23,r30,r31,r32⟩
end

end ElevenPilot.Path.C1222
