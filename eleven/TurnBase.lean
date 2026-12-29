module
public import ElevenNormals
public import ElevenSwing

@[expose] public section

/-!
# Extremal turns of two supporting lines at one outer square

The normal on arrival makes angle α, and the negative of the normal
on departure makes angle −γ, in the square's own frame. Maximizing
α+γ minimizes the required turn. The thresholds t and w here both
point *into* the square. Positive turns correspond to t+w > −1.
-/
namespace ElevenPilot.Turn
open Real ElevenOuter Filter Topology
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048

def Allowed (R t w x y α γ : ℝ) : Prop :=
  |y| ≤ x ∧ 1 ≤ x^2+y^2 ∧ (x+1/2)^2+(|y|+1/2)^2 ≤ R^2 ∧
  |α| ≤ π ∧ |γ| ≤ π ∧ t ≤ support x y α ∧ w ≤ support x (-y) γ

def Best (R t w _x _y α γ : ℝ) : Prop :=
  ∀ ⦃x' y' α' γ' : ℝ⦄, Allowed R t w x' y' α' γ' → α'+γ' ≤ α+γ

structure Level (R t w : ℝ) : Prop where
  rl : 2213/1000 ≤ R
  rh : R ≤ 1107/500
  tl : -1157/1000 ≤ t
  wl : -1157/1000 ≤ w
  pos : -1 < t+w

theorem Level.flip {R t w : ℝ} (h : Level R t w) : Level R w t :=
  ⟨h.rl,h.rh,h.wl,h.tl,by linarith only [h.pos]⟩

theorem Allowed.flip {R t w x y α γ : ℝ} (h : Allowed R t w x y α γ) :
    Allowed R w t x (-y) γ α := by
  simpa only [Allowed,abs_neg,neg_sq,neg_neg] using
    (show |y| ≤ x ∧ 1 ≤ x^2+y^2 ∧ (x+1/2)^2+(|y|+1/2)^2 ≤ R^2 ∧
         |γ| ≤ π ∧ |α| ≤ π ∧ w ≤ support x (-y) γ ∧ t ≤ support x y α from
       ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.2,h.2.2.2.2.2.1⟩)

theorem Best.flip {R t w x y α γ : ℝ} (h : Best R t w x y α γ) :
    Best R w t x (-y) γ α := by
  intro a b c d h'
  linarith only [h h'.flip]

private theorem cos_range {v : ℝ} (hv : |v| ≤ π+π/4) (hc : -7/10 < cos v) :
    |v| < π-π/4 := by
  have hw : |π - abs v| ≤ π/4 → False := by
    intro hw
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hw
    rw [cos_abs,cos_pi_sub,cos_abs,cos_pi_div_four] at h
    nlinarith only [hc,h,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  by_contra! h
  exact hw (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem side_range {x y t a : ℝ} (hxy : |y| ≤ x) (hn : 1 ≤ x^2+y^2)
    (ht : -1157/1000 ≤ t) (hh : t ≤ support x y a)
    (ha : |a| ≤ π ∨ |a-beta x y| ≤ π) : |a-beta x y| < π-π/4 ∧ |a| < π := by
  obtain ⟨d,hd,hx,hy,_⟩ := radial_center hxy hn
  obtain ⟨h₁,h₂⟩ := beta_bounds hxy hn
  have hb : |a-beta x y| ≤ π+π/4 := by
    rcases ha with h|h
    · exact (abs_sub a _).trans (add_le_add h (abs_le.mpr ⟨h₁,h₂⟩))
    · linarith only [h,pi_pos]
  have hc : -7/10 < cos (a-beta x y) := by
    by_contra! h
    have z := mul_le_mul_of_nonneg_left h (by linarith only [hd] : 0 ≤ d)
    linarith only [support_cos a hx hy,hh,ht,z,hd]
  have hv := cos_range hb hc
  exact ⟨hv,abs_lt.mpr ⟨by linarith only [(abs_lt.mp hv).1,h₁],
    by linarith only [(abs_lt.mp hv).2,h₂]⟩⟩

theorem Allowed.ranges {R t w x y α γ : ℝ} (h : Allowed R t w x y α γ)
    (l : Level R t w) : |α| < π ∧ |γ| < π ∧
        |α-beta x y| ≤ π ∧ |γ+beta x y| ≤ π ∧ α+γ < π := by
  obtain ⟨hxy,hn,_,ha,hg,ht,hw⟩ := h
  obtain ⟨ha',ha''⟩ := side_range hxy hn l.tl ht (.inl ha)
  obtain ⟨hg',hg''⟩ := side_range (y:=-y) (by rwa [abs_neg]) (by rwa [neg_sq]) l.wl hw (.inl hg)
  rw [beta_neg,sub_neg_eq_add] at hg'
  have a : |α-beta x y| ≤ π := by linarith only [ha',pi_pos]
  have b : |γ+beta x y| ≤ π := by linarith only [hg',pi_pos]
  exact ⟨ha'',hg'',a,b,support_turn hxy hn a b ht hw l.pos⟩

private def domain (R t w : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {v | Allowed R t w v.1 v.2.1 v.2.2.1 v.2.2.2}

private theorem domain_closed (R t w : ℝ) : IsClosed (domain R t w) := by
  unfold domain Allowed support
  simp only [Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop

private theorem domain_compact {R t w : ℝ} (l : Level R t w) : IsCompact (domain R t w) := by
  apply (isCompact_Icc (a:=((0:ℝ),(-3:ℝ),-π,-π)) (b:=((3:ℝ),(3:ℝ),π,π))).of_isClosed_subset
    (domain_closed R t w)
  rintro ⟨x,y,a,g⟩ ⟨hxy,_,hr,ha,hg,_⟩
  change |y| ≤ x at hxy
  change (x+1/2)^2+(|y|+1/2)^2 ≤ R^2 at hr
  have hx : 0 ≤ x := (abs_nonneg _).trans hxy
  have hx' : x ≤ 3 := by nlinarith only [hr,sq_nonneg (|y|+1/2),l.rl,l.rh]
  have hy := abs_le.mp (hxy.trans hx')
  exact ⟨⟨hx,hy.1,(abs_le.mp ha).1,(abs_le.mp hg).1⟩,
    ⟨hx',hy.2,(abs_le.mp ha).2,(abs_le.mp hg).2⟩⟩

theorem maximum {R t w x y a g : ℝ} (l : Level R t w) (h : Allowed R t w x y a g) :
    ∃ x' y' α γ, Allowed R t w x' y' α γ ∧ Best R t w x' y' α γ ∧ a+g ≤ α+γ := by
  obtain ⟨⟨x',y',α,γ⟩,h',b⟩ := (domain_compact l).exists_isMaxOn
    (show (domain R t w).Nonempty from ⟨(x,y,a,g),h⟩)
    (f:=fun p => p.2.2.1+p.2.2.2) (by fun_prop)
  exact ⟨x',y',α,γ,h',fun {u v i j} k => b (a:=(u,v,i,j)) k,b (a:=(x,y,a,g)) h⟩

private theorem tight_left {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) :
    support x y α = t := by
  have ha := (h.ranges l).1
  obtain ⟨hxy,hn,hr,_,hg,ht,hw⟩ := h
  apply le_antisymm _ ht
  by_contra! hp
  have f : ∀ᶠ v in 𝓝 α, t < support x y v := by
    exact continuousAt_const.eventually_lt (f:=fun _ => t) (g:=fun v => support x y v)
      (by unfold support; fun_prop) hp
  have j : ∀ᶠ v in 𝓝 α, |v| < π := continuousAt_id.abs.eventually_lt continuousAt_const ha
  obtain ⟨v,hv,ht',ha'⟩ := (f.and j).exists_gt
  have z := b (x':=x) (y':=y) (α':=v) (γ':=γ) ⟨hxy,hn,hr,ha'.le,hg,ht'.le,hw⟩
  linarith only [z,hv]

theorem tight {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) :
    support x y α = t ∧ support x (-y) γ = w :=
  ⟨tight_left l h b,tight_left l.flip h.flip b.flip⟩

private theorem support_cap {R x y a d : ℝ} (hxy : |y| ≤ x)
    (hr : (x+1/2)^2+(|y|+1/2)^2 ≤ R^2)
    (hd : 0 ≤ d) (h : (d+1/2)^2+1/4 = R^2) :
    support x y a ≤ d-1/2 := by
  have hx : 0 ≤ x := (abs_nonneg _).trans hxy
  have hsq : x^2+y^2 ≤ d^2 := by
    by_contra! hn
    have hlt : d < x+|y| := by
      nlinarith only [hn,hd,hx,abs_nonneg y,sq_abs y,mul_nonneg hx (abs_nonneg y)]
    linarith only [hn,hlt,h,hr,sq_abs y]
  have hs : (x*cos a+y*sin a)^2+(x*sin a-y*cos a)^2=x^2+y^2 := by
    linear_combination (x^2+y^2)*sin_sq_add_cos_sq a
  unfold support
  have hu : x*cos a+y*sin a ≤ d := by
    nlinarith only [hs,hsq,hd,sq_nonneg (x*sin a-y*cos a)]
  linarith only [tax_min a,hu]

theorem Best.nonneg {R t w x y α γ : ℝ} (l : Level R t w)
    (h : Allowed R t w x y α γ) (b : Best R t w x y α γ) : 0 ≤ α+γ := by
  let d := √(R^2-1/4)-1/2
  have hd : (d+1/2)^2+1/4 = R^2 := by
    unfold d
    rw [sub_add_cancel,sq_sqrt (by nlinarith [l.rl])]
    ring
  have hd' : 1 ≤ d := by
    have hpos : 0 ≤ d+1/2 := by unfold d; rw [sub_add_cancel]; positivity
    nlinarith only [l.rl,hpos,hd]
  have ht := support_cap (a:=α) h.1 h.2.2.1 (by linarith only [hd']) hd
  have hw := support_cap (a:=γ) h.flip.1 h.flip.2.2.1 (by linarith only [hd']) hd
  have z : Allowed R t w d 0 0 0 := by
    simp only [Allowed,support,neg_zero,cos_zero,sin_zero,abs_zero,abs_one,mul_one,
      mul_zero,add_zero]
    refine ⟨by linarith,by nlinarith,by linarith only [hd],
      pi_pos.le,pi_pos.le,h.2.2.2.2.2.1.trans ht,h.2.2.2.2.2.2.trans hw⟩
  simpa only [add_zero] using b z
