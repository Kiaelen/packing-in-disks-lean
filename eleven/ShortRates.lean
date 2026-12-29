module
public import ShortProfile

@[expose] public section

/-! Interpolating between three tariffs on adjacent ranges. -/
namespace ElevenPilot.Short.Profile
open Real Twelve
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {P : ℕ → Site} {f : Square → ℝ} {i : ℕ} {a b u v : ℤ}

theorem start_limited {d e : ℤ} (shape : (P i).body=(Strip.mk a b 1300000 1300000 d e).box)
    (ok : (upperCheck (Strip.mk a b 1300000 1300000 d e) u v && (P i).check)=true)
    (price : ∀ q : Square, (a:ℝ)≤localY q → localY q≤b → f q≤(P i).leave.rate q) :
    Start P f i (i+1) a b := by
  intro q hn hw hx hl hr
  obtain ⟨k,l,r,h,_⟩ := start_tile (P:=P) (i:=i) (f:=(P i).leave.rate)
    shape ok (fun _ => le_rfl) hn hw hx hl hr
  rw [show k=i by omega] at h
  exact ⟨i,le_rfl,by omega,h,price _ hl hr⟩

def triple (x y z : Price) (q : Square) := min (max (x.rate q) (y.rate q)) (z.rate q)

def leftGood (x y : Price) (a b : ℤ) := decide (x.x=y.x ∧
  y.c*1000000+y.y*a ≤ x.c*1000000+x.y*a ∧ y.c*1000000+y.y*b ≤ x.c*1000000+x.y*b)

private theorem order {x y : Price} {q : Square} (ok : leftGood x y a b=true)
    (l : (a:ℝ)≤localY q) (h : localY q≤b) : y.rate q≤x.rate q := by
  rw [leftGood,decide_eq_true_eq] at ok
  obtain ⟨p,q₁,q₂⟩ := ok
  have u := Int.cast_le (R:=ℝ) |>.mpr q₁
  have v := Int.cast_le (R:=ℝ) |>.mpr q₂
  push_cast at u v
  unfold Price.rate Price.plane
  rw [p]
  rcases le_total (y.y:ℝ) x.y with e|e
  · linarith only [u,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr l)]
  · linarith only [v,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]

theorem low_left {x y z : Price} (p : (P i).leave=x)
    (ok : leftGood x y a b=true) (q : Square)
    (l : (a:ℝ)≤localY q) (h : localY q≤b) : triple x y z q≤(P i).leave.rate q := by
  rw [p]
  exact min_le_of_left_le (max_le le_rfl (order ok l h))

theorem low_mid {x y z : Price} (p : (P i).leave=y)
    (ok : leftGood y x a b=true) (q : Square)
    (l : (a:ℝ)≤localY q) (h : localY q≤b) : triple x y z q≤(P i).leave.rate q := by
  rw [p]
  exact min_le_of_left_le (max_le (order ok l h) le_rfl)

theorem low_right {x y z : Price} (p : (P i).leave=z) (q : Square)
    (_l : (a:ℝ)≤localY q) (_h : localY q≤b) : triple x y z q≤(P i).leave.rate q := by
  rw [p]
  exact min_le_right _ _

end
end ElevenPilot.Short.Profile
