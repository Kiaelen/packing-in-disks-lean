module
public import RimChartError
public import RimChartBoard
@[expose] public section

/-! ## Rotated chart boxes satisfy the four local tests -/
namespace ElevenPilot.Clearing.Chart
open Real Twelve ElevenRoot Quadratic
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {q g : Square} {P B : Tile} {p : Sample} {a r d : ℝ} {t : Vec 26}
    {F : Fin 8 → Square}

private theorem axis (h : Sound p) (b : Centered B p)
    (hr : |r| ≤ 14/1000) (ha : a=val p.a+π+r) :
    0 ≤ B.u*cos a+B.v*sin a ∧ |B.u*sin a-B.v*cos a| ≤ 1/32 := by
  have hc : |B.u-cos (val p.a+π)| ≤ 21/1000000 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b.c,abs_le.mp h.ca]
  have hs : |B.v-sin (val p.a+π)| ≤ 21/1000000 := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp b.s,abs_le.mp h.sa]
  have h₁ : cos r=cos a*cos (val p.a+π)+sin a*sin (val p.a+π) := by
    rw [←cos_sub,show a-(val p.a+π)=r by linarith only [ha]]
  have h₂ : sin r=sin a*cos (val p.a+π)-cos a*sin (val p.a+π) := by
    rw [←sin_sub,show a-(val p.a+π)=r by linarith only [ha]]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hh
  constructor
  · linarith only [one_sub_sq_div_two_le_cos (x:=r),hh,h₁,
      abs_le.mp (product hc (abs_cos_le_one a)),abs_le.mp (product hs (abs_sin_le_one a))]
  · apply abs_le.mpr
    constructor <;> linarith only [h₂,abs_le.mp (abs_sin_le_abs.trans hr),
      abs_le.mp (product hc (abs_sin_le_one a)),abs_le.mp (product hs (abs_cos_le_one a))]

theorem enter (h : Sound p) (b : Centered B p)
    (hx : |q.a-val p.x| ≤ 5/1000) (hy : |q.b-val p.y| ≤ 5/1000)
    (hθ : |q.θ-g.θ-val p.a| ≤ 5/1000) (hd : |d| ≤ 9/1000) :
    Near B (anchorTile q (g.θ+d-π)) := by
  let r := q.θ-g.θ-d-val p.a
  have hr : |r| ≤ 14/1000 := by
    unfold r
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hθ,abs_le.mp hd]
  have he : q.θ-(g.θ+d-π) = val p.a+π+r := by unfold r;ring
  obtain ⟨hx,hy⟩ := world h hx hy hr
  obtain ⟨hc,hs⟩ := axis h b hr he
  refine ⟨?_,?_,hc,hs⟩
  · simp only [anchorTile,he]
    rw [cos_add _ r,sin_add _ r]
    unfold first second at hx
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hx,abs_le.mp b.x]
  · simp only [anchorTile,he]
    rw [cos_add _ r,sin_add _ r]
    unfold first second at hy
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hy,abs_le.mp b.y]

theorem enterAll (h : Enclosed t) (b : Simple F)
    (hd : |d-leading (F 6)| ≤ 43/10000) (i : Fin 8) :
    Near (canonical t i) (anchorTile (F i) ((F 6).θ+d-π)) :=
  by
    have y := (b 6).2.1
    change |(F 6).b-val 397530| ≤ 5/1000 at y
    have hd' : |d| ≤ 9/1000 := by
      unfold leading at hd
      norm_num [val] at y
      apply abs_le.mpr
      constructor <;> linarith only [abs_le.mp hd,abs_le.mp y]
    exact enter (sound i) (centered h i) (b i).1 (b i).2.1 (b i).2.2 hd'

theorem quarter (h : Near P B) (n : ℕ) : Near (orient P n) (orient B n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine ⟨ih.x,ih.y,?_,?_⟩
    · simpa only [orient,neg_mul_neg,add_comm] using ih.co
    · simp only [orient]
      rw [show -(orient P n).v*(orient B n).u -
          (orient P n).u* -(orient B n).v =
          (orient P n).u*(orient B n).v-(orient P n).v*(orient B n).u by ring]
      exact ih.sn

end
end ElevenPilot.Clearing.Chart
