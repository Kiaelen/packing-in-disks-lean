module
public import ShortBound

@[expose] public section

/-! ## Direction of an outer square preceding the final inner square

The three lower bounds on T.a give successively sharper limits of
35, 25 and 21 degrees on the direction relative to the final frame.
-/
namespace ElevenPilot.Short
open Twelve Real ElevenOuter Twelve.Three
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

structure EndRange (T : Square) : Prop where
  a : 34/100 ≤ T.a
  b : T.a ≤ 658/1000
  c : 32/100 ≤ T.b
  d : T.b ≤ 658/1000

structure Before (C T : Square) : Prop where
  normal : Normalized C
  outer : ¬ Inner C
  inner : Inner T
  sep : ∀ z, C.inside z → ¬T.inside z
  order : direction C ≤ direction T

variable {C T : Square} {a b : ℤ} {w : Cell} {code : ℕ}

private theorem Before.control (t : Before C T) (f : Fits w T)
    (angle : beta T.a T.b < degrees b) (h : Chord.test w a b 0 false code = true) :
    direction C ≤ T.θ+degrees a := by
  by_contra! bad
  refine Chord.test_sound t.normal t.inner t.outer (fun z ht hc => t.sep z hc ht)
    f (by linarith only [bad]) ?_ (by simp) h
  have g := t.order
  unfold direction at g ⊢
  linarith only [g,angle]

private theorem cap60 (hx : 0<T.a) (h : T.b≤17/10*T.a) : beta T.a T.b < degrees 1920 := by
  have k : T.b/T.a < √3 := by
    have h' : 17/10<√3 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg 3]
    exact lt_of_le_of_lt ((div_le_iff₀ hx).mpr h) h'
  rw [show degrees 1920=π/3 by unfold degrees unit; push_cast; ring,beta,←arctan_sqrt_three]
  exact arctan_strictMono k

private theorem cap54 (hx : 0<T.a) (h : T.b≤11/10*T.a) : beta T.a T.b < degrees 1728 := by
  have k : T.b/T.a ≤ (1+1/20)/(1-1*(1/20)) := by
    rw [div_le_iff₀ hx]
    linarith only [h,hx]
  have g := arctan_le_arctan_iff.mpr k
  rw [←arctan_add (by norm_num),arctan_one] at g
  unfold beta degrees unit
  push_cast
  linarith only [g,arctan_le_self (by norm_num : (0:ℝ)≤1/20),pi_gt_three]

private theorem cap67 (hx : 0<T.a) (h : T.b≤2*T.a) : beta T.a T.b < degrees 2160 := by
  have k : T.b/T.a ≤ (1+1/3)/(1-1*(1/3)) := by
    rw [div_le_iff₀ hx]
    linarith only [h]
  have g := arctan_le_arctan_iff.mpr k
  rw [←arctan_add (by norm_num),arctan_one] at g
  unfold beta degrees unit
  push_cast
  linarith only [g,arctan_le_self (by norm_num : (0:ℝ)≤1/3),pi_gt_three]

theorem Before.cap35 (t : Before C T) (z : EndRange T) (h : T.a≤4/10) :
    direction C ≤ T.θ+degrees 1120 := by
  rcases z with ⟨a,b,x,y⟩
  rcases le_total T.b (37/100) with k|k
  · have ok : Chord.test ⟨34000,32000,40000,37000⟩ 1120 1728 0 false
        0x6739002d018003261002ced800578a=true := by decide +kernel
    exact t.control (by norm_num [Fits]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
      (cap54 (by linarith) (by linarith)) ok
  rcases le_total T.b (57/100) with g|g
  · have ok : Chord.test ⟨34000,37000,40000,57000⟩ 1120 1920 0 false
        0x6715001cf3800337d001ce3c0057b1=true := by decide +kernel
    exact t.control (by norm_num [Fits]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
      (cap60 (by linarith) (by linarith)) ok
  have ok : Chord.test ⟨34000,57000,40000,65800⟩ 1120 2160 0 false
      0x702c001a444003613001cde00057c8=true := by decide +kernel
  exact t.control (by norm_num [Fits]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
    (cap67 (by linarith) (by linarith)) ok

theorem Before.cap25 (t : Before C T) (z : EndRange T) (l : 4/10≤T.a) (h : T.a≤45/100) :
    direction C ≤ T.θ+degrees 800 := by
  rcases z with ⟨a,b,x,y⟩
  have ok : Chord.test ⟨40000,32000,45000,65800⟩ 800 1920 0 false
      0x675f001c0e4007103001c57800b138000d1d400b193001c71c0057e0=true := by decide +kernel
  exact t.control (by norm_num [Fits]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
    (cap60 (by linarith) (by linarith)) ok

theorem Before.cap21 (t : Before C T) (z : EndRange T) (l : 45/100≤T.a) :
    direction C ≤ T.θ+degrees 672 := by
  rcases z with ⟨a,b,x,y⟩
  have ok : Chord.test ⟨45000,32000,65800,65800⟩ 672 1920 0 false
      0x6774001c2f400729d000d6a800723d00142b80057fd=true := by decide +kernel
  exact t.control (by norm_num [Fits]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩)
    (cap60 (by linarith) (by linarith)) ok

end
end ElevenPilot.Short
