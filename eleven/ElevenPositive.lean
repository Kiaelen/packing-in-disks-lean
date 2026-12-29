module
public import ElevenEndpoints

@[expose] public section

/-!
# Quadratic witnesses for a supporting line

An exact three-by-three positivity test gives a majorant for the
radial projection profile. The scalar witness t multiplies the unit
circle equation and is supplied independently for each test.
-/
namespace ElevenPilot.Path
open Twelve Twelve.Three Real
noncomputable section

set_option maxHeartbeats 1400000

private theorem positive_quad (a b c d e f u v : ℝ) (ha : 0<a)
    (hd : 0<4*a*c-b^2)
    (hf : c*d^2-b*d*e+a*e^2 < (4*a*c-b^2)*f) :
    0 < a*u^2 + b*u*v + c*v^2 + d*u + e*v + f := by
  let Δ := 4*a*c-b^2
  have h : 0 < Δ := hd
  have hh : 0 < 4*a*Δ*(a*u^2 + b*u*v + c*v^2 + d*u + e*v + f) := by
    rw [show 4*a*Δ*(a*u^2+b*u*v+c*v^2+d*u+e*v+f) =
      Δ*(2*a*u+b*v+d)^2+(Δ*v+2*a*e-b*d)^2+4*a*(Δ*f-(c*d^2-b*d*e+a*e^2)) by
        unfold Δ; ring]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg h.le (sq_nonneg _)) (sq_nonneg _))
      (mul_pos (by positivity) (sub_pos.mpr hf))
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4*a*Δ)).mp hh

def posQuad (a b c d e f : ℤ) : Bool :=
  decide (0<a ∧ 0<4*a*c-b*b ∧ c*d*d-b*d*e+a*e*e < (4*a*c-b*b)*f)

theorem posQuad_sound {a b c d e f : ℤ} (h : posQuad a b c d e f=true) (u v : ℝ) :
    0 < (a:ℝ)*u^2 + (b:ℝ)*u*v + (c:ℝ)*v^2 + (d:ℝ)*u + (e:ℝ)*v + f := by
  obtain ⟨ha,hb,hc⟩ := of_decide_eq_true h
  have ha' := Int.cast_lt (R:=ℝ) |>.mpr ha
  have hb' := Int.cast_lt (R:=ℝ) |>.mpr hb
  have hc' := Int.cast_lt (R:=ℝ) |>.mpr hc
  push_cast at ha' hb' hc'
  exact positive_quad _ _ _ _ _ _ _ _ ha' (by linarith only [hb']) (by linarith only [hc'])

def majorTest (x y t : ℤ) : Bool :=
  posQuad (10*(x+t)) (10*(x-y)) (10*(t-y)) (31*x-63042960)
    (5000000-31*y) (15500000-10*t)

def lineMajor (A B : ℝ) : Prop :=
  ∀ u v : ℝ, 0≤u → 0≤v → u^2+v^2=1 →
    ((1107/500)^2-1/2+(155/100)^2)*u < (1/2+A*u-B*v)*(2*(155/100)+u+v)

theorem majorTest_sound {x y t : ℤ} (h : majorTest x y t=true) :
    lineMajor ((x:ℝ)/1000000) ((y:ℝ)/1000000) := by
  intro u v _ _ he
  have hh := posQuad_sound h u v
  push_cast at hh
  linarith only [hh,congrArg (fun z : ℝ => (t:ℝ)*z) he]

def fastX (code : ℕ) : ℤ := .ofNat (code &&& 4194303)
def fastY (code : ℕ) : ℤ := .ofNat ((code >>> 22) &&& 4194303)
def fastT (code : ℕ) : ℤ := .ofNat (code >>> 44)

def fastTest (w : Cell) (k : ℤ) (code : ℕ) : Bool :=
  decide (65700≤w.a ∧ 0≤k ∧ k≤1440 ∧
    highForm (-(w.a+50000)) (-(w.b+50000)) k.toNat ≤ -fastX code*10000000 ∧
    highForm (-(w.b+50000)) (w.a+50000) k.toNat ≤ fastY code*10000000) &&
  majorTest (fastX code) (fastY code) (fastT code)

theorem fastTest_bound {q : Square} {w : Cell} {k : ℤ} {code : ℕ}
    (_hq : Normalized q) (iq : Inner q) (fw : Fits w q) (h : fastTest w k code=true) :
    ∃ X Y A B : ℝ, 1157/1000≤X ∧ q.a-1/2≤X ∧ X≤q.a+1/2 ∧ Y≤q.b+1/2 ∧
      0≤degrees k ∧ degrees k ≤ π/4 ∧ 0≤B ∧
      A≤X*cos (degrees k)+Y*sin (degrees k) ∧ X*sin (degrees k)-Y*cos (degrees k)≤B ∧
      lineMajor A B := by
  simp only [fastTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨xa,hk,ku,h₁,h₂⟩,major⟩ := h
  have hka := degrees_mono hk
  rw [zero_deg] at hka
  have hku := degrees_mono ku
  rw [eighth] at hku
  have hx := Int.cast_le (R:=ℝ) |>.mpr xa
  have h₁' := Int.cast_le (R:=ℝ) |>.mpr h₁
  have h₂' := Int.cast_le (R:=ℝ) |>.mpr h₂
  have v₁ := le_highForm (-(w.a+50000)) (-(w.b+50000)) k.toNat (by omega)
  have v₂ := le_highForm (-(w.b+50000)) (w.a+50000) k.toNat (by omega)
  have he : k.toNat*unit = degrees k := by rw [←degrees_nat,Int.toNat_of_nonneg hk]
  rw [he] at v₁ v₂
  push_cast at hx h₁' h₂' v₁ v₂
  refine ⟨(w.a:ℝ)/100000+1/2,(w.b:ℝ)/100000+1/2,_,_,?_,?_,?_,?_,hka,hku,?_,?_,?_,
    majorTest_sound major⟩
  · linarith only [hx]
  · have he : q.a^2+q.b^2<1 := iq
    have : q.a < 1 := by nlinarith only [he,sq_nonneg q.b,sq_nonneg (q.a-1)]
    linarith only [hx,this]
  · linarith only [fw.1]
  · linarith only [fw.2.1]
  · exact div_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) (by norm_num)
  · linarith only [v₁,h₁']
  · linarith only [v₂,h₂']

end
end ElevenPilot.Path
