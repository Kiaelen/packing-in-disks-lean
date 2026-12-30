module
public import P1222State0
public import P1222State1
public import X1222Tiles

@[expose] public section
set_option Elab.async false

namespace ElevenPilot.Path.C1222
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

open Twelve
noncomputable section
def p1_0 (i : ℕ) : ℕ :=
  let x : ℕ := 0x2000000000000000000000200001
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a1_0 : advance initial v1_0 blank blank blank initial.size initial.size initial.size p1_0=true := by decide +kernel
def p1_1 (i : ℕ) : ℕ :=
  let x : ℕ := 0x2000000000000000000000200001
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a1_1 : advance initial v1_1 blank blank blank initial.size initial.size initial.size p1_1=true := by decide +kernel
def p1_2 (i : ℕ) : ℕ :=
  let x : ℕ := 0x2000000000000000000000200001
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a1_2 : advance initial v1_2 blank blank blank initial.size initial.size initial.size p1_2=true := by decide +kernel
def p1_3 (i : ℕ) : ℕ :=
  let x : ℕ := 0x2000000000000000000000200001
  (x >>> (196*(i%32))) &&& 0xfffffffffffffffffffffffffffffffffffffffffffffffff
theorem a1_3 : advance initial v1_3 blank blank blank initial.size initial.size initial.size p1_3=true := by decide +kernel
theorem d1_01a0 : PairSpan v1_0 v1_1 blank m1_01 m1_10 1 0 2 := verifyPairs (by decide +kernel)
theorem d1_02a0 : PairSpan v1_0 v1_2 blank m1_02 m1_20 3 0 2 := verifyPairs (by decide +kernel)
theorem d1_03a0 : PairSpan v1_0 v1_3 blank m1_03 m1_30 5 0 2 := verifyPairs (by decide +kernel)
theorem d1_12a0 : PairSpan v1_1 v1_2 blank m1_12 m1_21 2 0 2 := verifyPairs (by decide +kernel)
theorem d1_13a0 : PairSpan v1_1 v1_3 blank m1_13 m1_31 4 0 2 := verifyPairs (by decide +kernel)
theorem d1_23a0 : PairSpan v1_2 v1_3 blank m1_23 m1_32 2 0 2 := verifyPairs (by decide +kernel)
theorem stage1 {q t u v : Square} (h : FourCycleAll q t u v 1 2 2 2) (keys : ArgSpan args 0 argCount) (old : Present q t u v board0) : Present q t u v board1 := by
  obtain ⟨i,j,k,l,st⟩ := old
  have kn0 := known_of (P:=v1_0) keys (by decide +kernel)
  obtain ⟨i0,h0,pr0⟩ := advance_sound kn0 a1_0 st.a st.b.index st.c.index st.d.index st.ab st.ac st.ad
  have kn1 := known_of (P:=v1_1) keys (by decide +kernel)
  obtain ⟨i1,h1,pr1⟩ := advance_sound kn1 a1_1 st.b st.a.index st.c.index st.d.index st.ba st.bc st.bd
  have kn2 := known_of (P:=v1_2) keys (by decide +kernel)
  obtain ⟨i2,h2,pr2⟩ := advance_sound kn2 a1_2 st.c st.a.index st.b.index st.d.index st.ca st.cb st.cd
  have kn3 := known_of (P:=v1_3) keys (by decide +kernel)
  obtain ⟨i3,h3,pr3⟩ := advance_sound kn3 a1_3 st.d st.a.index st.b.index st.c.index st.da st.db st.dc
  have g01 : Both q t 1 := ⟨by decide,by decide,h.plus.adjacent.1,h.tq⟩
  have g02 : Both q u 3 := ⟨by decide,by decide,h.plus.qu,h.plus.uq⟩
  have g03 : Both q v 5 := ⟨by decide,by decide,h.qv,h.plus.adjacent.2.2.2⟩
  have g12 : Both t u 2 := ⟨by decide,by decide,h.plus.adjacent.2.1,h.ut⟩
  have g13 : Both t v 4 := ⟨by decide,by decide,h.plus.tv,h.plus.vt⟩
  have g23 : Both u v 2 := ⟨by decide,by decide,h.plus.adjacent.2.2.1,h.vu⟩
  obtain ⟨r01,r10⟩ := usePairs d1_01a0 g01 h0 h1 pr0 pr1 st.ab
  obtain ⟨r02,r20⟩ := usePairs d1_02a0 g02 h0 h2 pr0 pr2 st.ac
  obtain ⟨r03,r30⟩ := usePairs d1_03a0 g03 h0 h3 pr0 pr3 st.ad
  obtain ⟨r12,r21⟩ := usePairs d1_12a0 g12 h1 h2 pr1 pr2 st.bc
  obtain ⟨r13,r31⟩ := usePairs d1_13a0 g13 h1 h3 pr1 pr3 st.bd
  obtain ⟨r23,r32⟩ := usePairs d1_23a0 g23 h2 h3 pr2 pr3 st.cd
  exact ⟨i0,i1,i2,i3,h0,h1,h2,h3,r01,r02,r03,r10,r12,r13,r20,r21,r23,r30,r31,r32⟩
end

end ElevenPilot.Path.C1222
