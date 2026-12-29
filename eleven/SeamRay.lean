module
public import SeamTree
@[expose] public section

/-! # Projecting the profiles onto a prescribed position

For the local center (X,-Y) both X and Y are nonnegative.  The
incoming separator has relative angle α. At the other end we use the
reflected square in the perpendicular frame, whose center is (Y,-X).
In each case a lower price p forces the angle below a threshold.
-/
namespace ElevenPilot.Pressure.Seam
open Real Twelve Twelve.Three StarterPanel Ledger
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def cost (x : Rung) (b : Bool) : ℤ := if b then x.left else x.right

def shade (c : Cell) : Cell := ⟨-c.c,-c.d,-c.a,-c.b⟩
def swap (c : Cell) : Cell := ⟨c.b,c.a,c.d,c.c⟩

def clear (x : Rung) (c : Cell) (b : Bool) (p : ℤ) : Bool :=
  let z := p-cost x b
  decide (0 < x.neg ∨ z ≤ -184320) ||
  StarterPanel.exclude (shade c) (max 0 x.lo) (-5760) ((z+31)/32)

def ray (A : Atlas) (c : Cell) (b : Bool) (p : ℤ) : ℕ → ℕ → Bool
  | 0, i => clear (A.get i) c b p
  | d+1, i => clear (A.get i) c b p ||
    (ray A c b p d (2*i) && ray A c b p d (2*i+1))

noncomputable section
structure Exposure (b : Bool) (x : Rung) (o : Square) (u t r : ℝ) : Prop where
  angle : |u| ≤ π
  nonneg : 0 ≤ t
  bound : t ≤ support o.a (-o.b) u
  info : x.Fits t r b

variable {x : Rung} {A : Atlas} {D : Ledger} {o : Square} {c : Cell}
  {b : Bool} {u t r : ℝ} {p : ℤ} {i j d : ℕ}

theorem clear_sound (hc : Fits c o) (he : Exposure b x o u t r)
    (h : clear x c b p = true) : tick p ≤ r-u := by
  simp only [clear,Bool.or_eq_true,decide_eq_true_eq] at h
  have hr : tick (cost x b) ≤ r := he.info.2.2
  obtain ⟨ha,hb⟩ := abs_le.mp he.angle
  rcases h with (hn|hz)|hx
  · have hp : (0:ℝ) < x.neg := by exact_mod_cast hn
    have hq := he.info.2.1
    unfold level at hq
    linarith only [hq,hp,he.nonneg]
  · have hz' := tick_mono hz
    unfold tick turnUnit at hr hz'
    push_cast at hz'
    unfold tick turnUnit
    linarith only [hr,hz',hb]
  by_contra! he'
  let q : Square := ⟨-o.a,-o.b,0⟩
  have fit : Fits (shade c) q := by
    simp only [Fits,shade,q,Int.cast_neg,mul_neg,neg_le_neg_iff]
    exact ⟨hc.2.2.1,hc.2.2.2,hc.1,hc.2.1⟩
  have upper : -u ≤ degrees ((p-cost x b+31)/32) := by
    have hh : (p:ℝ)-cost x b ≤ 32*↑((p-cost x b+31)/32 : ℤ) := by
      exact_mod_cast (show p-cost x b ≤ 32*((p-cost x b+31)/32) by omega)
    unfold tick turnUnit at hr he'
    unfold degrees unit
    linarith only [hr,he',mul_le_mul_of_nonneg_right hh pi_pos.le]
  apply exclude_sound (a := -u) (h := -t) hx fit
  · norm_num [q,degrees,unit]; linarith only [hb]
  · simpa only [q,sub_zero] using upper
  · simp only [q,sub_zero]; linarith only [hb]
  · simp only [q,sub_zero]; linarith only [ha]
  · rw [neg_neg]
    rcases max_choice (0:ℤ) x.lo with hmx|hmx
    · rw [hmx,Int.cast_zero,zero_div]; exact he.nonneg
    · rw [hmx]; exact he.info.1
  · rw [roof_eq]
    have hy := he.bound
    simp only [q,sub_zero,cos_neg,sin_neg,abs_neg,support] at hy ⊢
    linarith only [hy]

theorem ray_sound (ha : A.verify D = true) (hc : Fits c o)
    (he : Exposure b (A.get j) o u t r)
    (hi : 0 < i) (hd : Descend d i j) (hj : j < 2*D.n)
    (h : ray A c b p d i = true) : tick p ≤ r-u := by
  have small (k l : ℕ) (hk : 0 < k) (hl : Descend l k j)
      (hz : clear (A.get k) c b p = true) : tick p ≤ r-u :=
    clear_sound hc ⟨he.angle,he.nonneg,he.bound,(Atlas.pass ha hk hl hj he.info).2⟩ hz
  induction d generalizing i with
  | zero => rw [ray] at h; exact small _ _ hi hd h
  | succ d ih =>
    simp only [ray,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|h
    · exact small _ _ hi hd h
    · rw [Descend] at hd
      rcases hd with hd|hd
      · exact ih (by omega) hd h.1
      · exact ih (by omega) hd h.2

def rev (o : Square) : Square := ⟨o.b,o.a,-o.θ⟩
theorem swap_fit (h : Fits c o) : Fits (swap c) (rev o) :=
  ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

structure Focus (A : Atlas) (D : Ledger) (o : Square) (z : ℝ) : Prop where
  left : ∃ i u t r, i < D.n ∧ Exposure true (A.get (D.n+i)) o u t r ∧ r-u = o.θ-z
  right : ∃ i u t r, i < D.n ∧ Exposure false (A.get (D.n+i)) (rev o) u t r ∧
    r-u = z+tick 75680-o.θ

variable {z : ℝ}

theorem lower (ha : A.verify D = true) (hc : Fits c o) (hf : Focus A D o z)
    (h : ray A c true p D.depth 1 = true) : tick p ≤ o.θ-z := by
  obtain ⟨i,u,t,r,hi,he,hh⟩ := hf.left
  exact (ray_sound ha hc he (by decide) (from_root hi) (by omega) h).trans hh.le

theorem upper (ha : A.verify D = true) (hc : Fits c o) (hf : Focus A D o z)
    (h : ray A (swap c) false (75680-p) D.depth 1 = true) : o.θ-z ≤ tick p := by
  obtain ⟨i,u,t,r,hi,he,hh⟩ := hf.right
  have h₁ := (ray_sound ha (swap_fit hc) he (by decide) (from_root hi) (by omega) h).trans hh.le
  unfold tick at h₁ ⊢
  push_cast at h₁
  linarith only [h₁]

end
end ElevenPilot.Pressure.Seam
