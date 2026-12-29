module
public import ClearingAffine

@[expose] public section
/-! ## Linear consequences of the three short-sector prices

A chord is supplied as an integer intercept and slope. We check its
values at both ends of the requested interval against both affine
pieces. This works for rounded slopes and singleton intervals.
-/
namespace ElevenPilot.Clearing
open Real Twelve
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 1536

/-- First pair for Y = F[6].b, second pair for w = -F[0].b.
The intercepts have scale 10^14 and the slopes have scale 10^8. -/
structure Discount where
  vc : ℤ
  sc : ℤ
  wc : ℤ
  tc : ℤ

namespace Discount

structure Bend where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Bend.check (g : Bend) (q r l u : ℤ) : Bool :=
  decide (q+r*l ≤ min (g.a*l + g.b*1000000) (g.c*l + g.d*1000000) ∧
          q+r*u ≤ min (g.a*u + g.b*1000000) (g.c*u + g.d*1000000))

def Bend.rate (g : Bend) (x : ℝ) :=
  min ((g.a:ℝ)/100000000*x+(g.b:ℝ)/100000000) ((g.c:ℝ)/100000000*x+(g.d:ℝ)/100000000)

private theorem linear {q r l u a b : ℤ} {x : ℝ}
    (hl : l ≤ 1000000*x) (hu : 1000000*x ≤ u)
    (pl : q+r*l ≤ a*l+b*1000000) (pu : q+r*u ≤ a*u+b*1000000) :
    (q:ℝ)+r*(1000000*x) ≤ 100000000000000*((a:ℝ)/100000000*x+(b:ℝ)/100000000) := by
  have ll := Int.cast_le (R:=ℝ) |>.mpr pl
  have uu := Int.cast_le (R:=ℝ) |>.mpr pu
  push_cast at ll uu
  rcases le_total (r:ℝ) a with k|k
  · linarith only [ll,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hl)]
  · linarith only [uu,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr hu)]

theorem Bend.sound {g : Bend} {q r l u : ℤ} {x : ℝ}
    (hl : l ≤ 1000000*x) (hu : 1000000*x ≤ u) (ok : g.check q r l u=true) :
    (q:ℝ)+r*(1000000*x) ≤ 100000000000000*g.rate x := by
  obtain ⟨p,t⟩ := of_decide_eq_true ok
  rw [le_min_iff] at p t
  unfold Bend.rate
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100000000000000)]
  exact le_min (linear hl hu p.1 t.1) (linear hl hu p.2 t.2)

structure Terms where
  left : Bend
  right : Bend
  fee : ℤ

def terms : ℕ → Terms
  | 0 => ⟨⟨94000000,0,60000000,13940000⟩,
          ⟨275000000,-173210593,134090000,-109801093⟩,48000⟩
  | 1 => ⟨⟨84000000,-33630000,65300000,-22415000⟩,
          ⟨164000000,-88080000,127000000,-68603200⟩,48000⟩
  | 2 => ⟨⟨96000000,-39300000,65300000,-22415000⟩,
          ⟨164000000,-88080000,127000000,-68603200⟩,48000⟩
  | _ => ⟨⟨94000000,-37367820,94000000,-37367820⟩,
          ⟨134090000,-72433273,134090000,-72433273⟩,750⟩

def allowed (i : ℕ) (B : Domain) : Bool :=
  if i=0 then decide ((B 0).Y ≤ -340000)
  else if i≤2 then decide (290000 ≤ (B 6).y ∧ (B 6).Y ≤ 625000 ∧
    -560000 ≤ (B 0).y ∧ (B 0).Y ≤ -470000)
  else decide (360000 ≤ (B 6).y ∧ (B 6).Y ≤ 410000 ∧
    -560000 ≤ (B 0).y ∧ (B 0).Y ≤ -520000)

def row (d : Discount) (i : ℕ) : Row :=
  Row.pair 0 6 ⟨0,d.tc,100000000⟩ ⟨0,-d.sc,-100000000⟩
    ((314159266+(terms i).fee)*1000000-d.vc-d.wc)

def valid (d : Discount) (i : ℕ) (B : Domain) : Bool :=
  decide (i<4 ∧ allowed i B=true ∧
    (terms i).left.check d.vc d.sc (B 6).y (B 6).Y=true ∧
    (terms i).right.check d.wc d.tc (-(B 0).Y) (-(B 0).y)=true)

end Discount
end
end ElevenPilot.Clearing
