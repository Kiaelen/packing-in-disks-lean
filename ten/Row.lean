module

public import Arms
public import TenEight
public import TenCapacity

@[expose] public section
/-! ## The middle row and the two vertical squares -/
namespace Twelve.TenClass
open Real TenMeasure Rigid TenArc
noncomputable section
set_option maxHeartbeats 1200000

variable {Q : Fin 10 → Square} {U : Finset (Fin 10)}

structure Parameters where
  a : ℝ
  b : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  ha : 1 ≤ a
  ha' : a ≤ Ten.L
  hb : 1 ≤ b
  hb' : b ≤ Ten.L
  ht : -Ten.L ≤ t
  htu : t+1 ≤ u
  huv : u+1 ≤ v
  hvw : v+1 ≤ w
  hw : w ≤ Ten.L

def Parameters.sites (p : Parameters) := Ten.centers p.a p.b p.t p.u p.v p.w

def Realizes (Q : Fin 10 → Square) (x y : ℝ) : Prop :=
  ∃ i, center (Q i) = (x,y) ∧ aligned (Q i)

def Fits (Q : Fin 10 → Square) : Prop :=
  ∃ p : Parameters, ∀ i, ∃ j, center (Q j) = p.sites i ∧ aligned (Q j)

lemma vertical_bound (P : Packing Q (9/2)) (S : Spokes Q U) {i : Fin 10} (hi : i ∉ U)
    (hin : Inner (Q i)) (ai : aligned (Q i)) (yi : (center (Q i)).2 = 0)
    {e : ℝ} (he : |e|=1) :
    ∃ d : ℝ, 1 ≤ d ∧ d ≤ Ten.L ∧ Realizes Q 0 (e*d) := by
  obtain ⟨j,hj,d,hd,hc,al⟩ := S.north e he
  refine ⟨d,?_,hd.2,j,hc,al⟩
  have gap := aligned_gap P (show i ≠ j by intro h; apply hi; exact h.symm ▸ hj) ai al
  rw [hc,yi] at gap
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,he,one_mul,
    abs_of_pos (band_bounds hd).1] at gap
  exact gap.resolve_left (not_le.mpr (center_small hin).1)

/-- Once two aligned centers are one unit apart in horizontal projection,
both are on the horizontal axis, on opposite sides of the origin. -/
theorem ordered_row (P : Packing Q (9/2)) (S : Spokes Q U)
    {i j : Fin 10} (hi : i ∉ U) (hj : j ∉ U)
    (hin : Inner (Q i)) (hjn : Inner (Q j))
    (ai : aligned (Q i)) (aj : aligned (Q j))
    (sep : (center (Q i)).1+1 ≤ (center (Q j)).1) : Fits Q := by
  have xi := (center_small hin).1
  have xj := (center_small hjn).1
  have ui : (center (Q i)).1 < 0 := by linarith [(abs_lt.mp xj).2]
  have vj : 0 < (center (Q j)).1 := by linarith [(abs_lt.mp xi).1]
  have yi := (axis hin ai (emptyCorners P S.corners hi)).resolve_left ui.ne
  have yj := (axis hjn aj (emptyCorners P S.corners hj)).resolve_left vj.ne'
  obtain ⟨a,ha,ha',ca⟩ := vertical_bound P S hi hin ai yi abs_one
  obtain ⟨b,hb,hb',cb⟩ := vertical_bound P S hi hin ai yi (show |(-1:ℝ)|=1 by norm_num)
  obtain ⟨l,hl,d,hd,cl,al⟩ := S.east (-1) (by norm_num)
  obtain ⟨r,hr,w,hw,cr,ar⟩ := S.east 1 abs_one
  rw [neg_one_mul] at cl cb
  rw [one_mul] at cr ca
  have left := aligned_gap P (show i ≠ l by intro h; apply hi; exact h.symm ▸ hl) ai al
  have right := aligned_gap P (show j ≠ r by intro h; apply hj; exact h.symm ▸ hr) aj ar
  rw [cl,yi] at left
  rw [cr,yj] at right
  norm_num only [sub_zero,sub_neg_eq_add,abs_zero,show ¬(1:ℝ) ≤ 0 by norm_num,or_false] at left right
  have tu : -d+1 ≤ (center (Q i)).1 := by
    rcases le_abs.mp left with h|h <;> linarith [(abs_lt.mp xi).1,(band_bounds hd).1]
  have vw : (center (Q j)).1+1 ≤ w := by
    rcases le_abs.mp right with h|h <;> linarith [(abs_lt.mp xj).2,(band_bounds hw).1]
  let p : Parameters := ⟨a,b,-d,(center (Q i)).1,(center (Q j)).1,w,
    ha,ha',hb,hb',neg_le_neg hd.2,tu,sep,vw,hw.2⟩
  have corn (x y : ℝ) (hx : |x|=1) (hy : |y|=1) : Realizes Q x y := by
    obtain ⟨k,_,h⟩ := S.corners x y hx hy
    exact ⟨k,h⟩
  refine ⟨p,?_⟩
  intro k
  fin_cases k
  · exact corn (-1) 1 (by norm_num) abs_one
  · exact ca
  · exact corn 1 1 abs_one abs_one
  · exact ⟨l,cl,al⟩
  · exact ⟨i,show center _ = ((center (Q i)).1, 0) by rw [← yi],ai⟩
  · exact ⟨j,show center _ = ((center (Q j)).1, 0) by rw [← yj],aj⟩
  · exact ⟨r,cr,ar⟩
  · exact corn (-1) (-1) (by norm_num) (by norm_num)
  · exact cb
  · exact corn 1 (-1) abs_one (by norm_num)

theorem horizontal_row (P : Packing Q (9/2)) (S : Spokes Q U)
    {i j : Fin 10} (hi : i ∉ U) (hj : j ∉ U)
    (hin : Inner (Q i)) (hjn : Inner (Q j))
    (ai : aligned (Q i)) (aj : aligned (Q j))
    (sep : 1 ≤ |(center (Q i)).1 - (center (Q j)).1|) : Fits Q := by
  rcases le_abs.mp sep with h|h
  · exact ordered_row P S hj hi hjn hin aj ai (by linarith)
  · exact ordered_row P S hi hj hin hjn ai aj (by linarith)

theorem fits_rotated (P : Packing Q (9/2)) (S : Spokes Q U)
    {i j : Fin 10} (hi : i ∉ U) (hj : j ∉ U)
    (hin : Inner (Q i)) (hjn : Inner (Q j)) (hne : i ≠ j) :
    ∃ β, Fits (fun k => turn β (Q k)) := by
  have ai := both_straight P S hi hj hin hjn hne
  have aj := both_straight P S hj hi hjn hin hne.symm
  rcases aligned_gap P hne ai aj with h|h
  · exact ⟨0, by simpa only [turn_zero] using horizontal_row P S hi hj hin hjn ai aj h⟩
  · refine ⟨π/2, horizontal_row (turn_packing P _) S.rotate hi hj hin hjn
          (aligned_add_half_pi ai) (aligned_add_half_pi aj) ?_⟩
    simpa only [center_add_half_pi] using h

end
end Twelve.TenClass
